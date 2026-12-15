#!/usr/bin/env node
// lean-rules - declarative Lean 4 lint-rule runner.
//
// Loads YAML rule files (the pi-lens rule schema: id, language, severity,
// message, note, rule = {regex} | {any: [...]} | {all: [...]}) and scans
// Lean sources for violations. Composite conditions nest recursively:
//   any = at least one child matches; all = every child matches.
// Rust-regex inline flags ((?m), (?i), (?s)) are translated to JS flags;
// a rule whose pattern cannot compile in JS is reported as a
// RULE_COMPILE_WARNING, never a crash.
//
// Usage:
//   lean-rules [files-or-dirs...] [--profile default|kernel|all] [--rules <dir>]... [--config lean-project.toml] [--json] [--min-severity warning|error]
//   (both `--flag value` and `--flag=value` forms are accepted; with no
//    positional targets, scans the current directory recursively for *.lean)
// Exit codes: 0 = no findings at or above the severity floor, 1 = findings,
// 2 = usage error.

import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import yaml from "js-yaml";
import { parseToml, findConfig, checkArchitecture } from "./lean-architecture.mjs";

const SEVERITY_ORDER = { hint: 0, info: 1, warning: 2, error: 3 };
const VALID_PROFILES = new Set(["core", "default", "kernel", "sair", "fluid-pde", "p2m", "all"]);
const DEFAULT_RULES_DIR = path.join(path.dirname(fileURLToPath(import.meta.url)), "..", "rules");
const USAGE_LINE =
  "usage: lean-rules [files-or-dirs...] [--profile core|default|kernel|sair|fluid-pde|p2m|all] [--rules <dir>]... [--config lean-project.toml] [--json] [--min-severity warning|error]";

export class CliUsageError extends Error {
  constructor(message) {
    super(message);
    this.name = "CliUsageError";
  }
}

export function parseArgs(argv) {
  const opts = {
    targets: [],
    rulesDirs: [],
    json: false,
    minSeverity: "warning",
    profile: "default",
    profileExplicit: false,
    help: false,
  };
  let positionalOnly = false;
  const takeValue = (flag, inlineVal, nextIdx) => {
    if (inlineVal !== undefined) {
      if (inlineVal.length === 0) throw new CliUsageError(`missing value for ${flag}`);
      return { value: inlineVal, nextIdx };
    }
    if (nextIdx + 1 >= argv.length) throw new CliUsageError(`missing value for ${flag}`);
    return { value: argv[nextIdx + 1], nextIdx: nextIdx + 1 };
  };

  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (positionalOnly) {
      opts.targets.push(a);
      continue;
    }
    if (a === "--") {
      positionalOnly = true;
      continue;
    }
    if (a === "--help" || a === "-h") {
      opts.help = true;
      continue;
    }
    if (a === "--json") {
      opts.json = true;
      continue;
    }
    const eqIdx = a.startsWith("--") ? a.indexOf("=") : -1;
    const flag = eqIdx >= 0 ? a.slice(0, eqIdx) : a;
    const inlineVal = eqIdx >= 0 ? a.slice(eqIdx + 1) : undefined;
    if (flag === "--rules") {
      const { value, nextIdx } = takeValue(flag, inlineVal, i);
      opts.rulesDirs.push(value);
      i = nextIdx;
    } else if (flag === "--config") {
      const { value, nextIdx } = takeValue(flag, inlineVal, i);
      opts.config = value;
      i = nextIdx;
    } else if (flag === "--min-severity") {
      const { value, nextIdx } = takeValue(flag, inlineVal, i);
      opts.minSeverity = value;
      i = nextIdx;
    } else if (flag === "--profile") {
      const { value, nextIdx } = takeValue(flag, inlineVal, i);
      opts.profile = value.toLowerCase();
      opts.profileExplicit = true;
      i = nextIdx;
    } else if (a.startsWith("-")) {
      throw new CliUsageError(`unknown option: ${a}`);
    } else {
      opts.targets.push(a);
    }
  }
  if (!(opts.minSeverity in SEVERITY_ORDER)) {
    throw new CliUsageError(`unknown severity: ${opts.minSeverity}`);
  }
  if (!VALID_PROFILES.has(opts.profile)) {
    throw new CliUsageError(`unknown profile: ${opts.profile} (expected core|default|kernel|sair|fluid-pde|p2m|all)`);
  }
  return opts;
}

export function toJsRegex(pattern) {
  // Multiline is the DEFAULT (the host scanner applies line-anchored
  // semantics to every rule; some corpus patterns rely on it without
  // carrying an inline (?m)). Hoist only leading (?[ims]+) prefixes into
  // the JS flag set; remaining inline/scoped modifiers (e.g. mid-pattern (?i),
  // (?-i), ES2025 (?i:...)) fail closed (null) for Node 22 compatibility.
  const flagSet = new Set(["g", "m"]);
  let p = String(pattern);
  let m;
  while ((m = /^\(\?([ims]+)\)/.exec(p)) !== null) {
    for (const ch of m[1]) flagSet.add(ch);
    p = p.slice(m[0].length);
  }
  let inClass = false;
  for (let i = 0; i < p.length; i++) {
    const ch = p[i];
    if (ch === "\\") { i++; continue; }
    if (ch === "[" && !inClass) { inClass = true; continue; }
    if (ch === "]" && inClass) { inClass = false; continue; }
    if (!inClass && ch === "(" && p[i + 1] === "?") {
      const nxt = p[i + 2];
      if (nxt !== ":" && nxt !== "=" && nxt !== "!" && nxt !== "<") return null;
    }
  }
  try {
    return new RegExp(p, [...flagSet].join(""));
  } catch {
    return null;
  }
}

// Lean-aware mask: replace comments and string literals with spaces while
// preserving every newline, so line/column arithmetic on the masked text is
// identical to the raw source. An audit gate that cannot tell prose from code
// is unsound in both directions: it flags a comment that SAYS "no sorry" and it
// green-lights a proof whose only remaining `sorry` sits inside a docstring.
// Rules therefore match against masked code by default; a rule that really
// targets prose opts in with `scope: any`.
export function maskLeanNonCode(text) {
  const out = text.split("");
  const blank = (i) => { if (out[i] !== "\n") out[i] = " "; };
  let i = 0;
  const n = text.length;
  while (i < n) {
    const ch = text[i];
    const next = text[i + 1];
    // line comment
    if (ch === "-" && next === "-") {
      while (i < n && text[i] !== "\n") { blank(i); i++; }
      continue;
    }
    // block comment, Lean nests them
    if (ch === "/" && next === "-") {
      let depth = 0;
      while (i < n) {
        if (text[i] === "/" && text[i + 1] === "-") { depth++; blank(i); blank(i + 1); i += 2; continue; }
        if (text[i] === "-" && text[i + 1] === "/") { depth--; blank(i); blank(i + 1); i += 2; if (depth === 0) break; continue; }
        blank(i); i++;
      }
      continue;
    }
    // string literal
    if (ch === '"') {
      blank(i); i++;
      while (i < n) {
        if (text[i] === "\\") { blank(i); if (i + 1 < n) blank(i + 1); i += 2; continue; }
        if (text[i] === '"') { blank(i); i++; break; }
        if (text[i] === "\n") { i++; break; } // unterminated: do not swallow the file
        blank(i); i++;
      }
      continue;
    }
    i++;
  }
  return out.join("");
}

// Inspect ordinary theorem and lemma tactic bodies using the masked source.
// A dedented command ends the span. Unsupported headers, including a
// type-level let with its own assignment, are left to Lean's parser.
function theoremProofs(code) {
  const lines = code.split("\n");
  const proofs = [];
  const header = /^([ \t]*)(?:@\[[^\n]*\][ \t]*)*(?:(?:private|protected|public|noncomputable|scoped)[ \t]+)*(?:theorem|lemma)[ \t]+/;
  for (let line = 0; line < lines.length; line++) {
    const match = header.exec(lines[line]);
    if (!match) continue;
    const indent = match[1].length;
    let end = line + 1;
    while (end < lines.length && (!lines[end].trim()
      || lines[end].length - lines[end].trimStart().length > indent)) end++;
    const declaration = lines.slice(line, end).join("\n");
    let nesting = 0;
    for (let pos = match[0].length; pos < declaration.length; pos++) {
      const ch = declaration[pos];
      if ("([{\u27e8".includes(ch)) nesting++;
      if (")]}\u27e9".includes(ch)) nesting--;
      if (nesting !== 0 || ch !== ":" || declaration[pos + 1] !== "=") continue;
      const signature = declaration.slice(0, pos);
      const body = /^\s*by\b([\s\S]*)/.exec(declaration.slice(pos + 2));
      if (body && !/\blet\b/.test(signature)) {
        const tactics = body[1].split("\n");
        const where = tactics.findIndex((row) => /^[ \t]*where[ \t]*\r?$/.test(row));
        const codeLines = (where < 0 ? tactics : tactics.slice(0, where))
          .map((row) => row.trim()).filter(Boolean).join("\n");
        proofs.push({ text: codeLines, line: line + 1 });
      }
      break;
    }
    line = end - 1;
  }
  return proofs;
}

// Evaluate a rule node against the content. Returns the matching pattern
// strings or null when the node does not match. A regex node matches only if
// the compiled pattern actually MATCHES the content (compile success is not
// a match). Regexes carry the g flag, so lastIndex is reset before every test.
function evalNode(node, content, compiled) {
  if (typeof node === "string") {
    const re = compiled(node);
    if (!re) return null;
    re.lastIndex = 0;
    return re.test(content) ? [node] : null;
  }
  if (node.regex !== undefined) {
    const re = compiled(node.regex);
    if (!re) return null;
    re.lastIndex = 0;
    return re.test(content) ? [node.regex] : null;
  }
  if (Array.isArray(node.any)) {
    for (const child of node.any) {
      const r = evalNode(child, content, compiled);
      if (r) return r;
    }
    return null;
  }
  if (Array.isArray(node.all)) {
    const hits = [];
    for (const child of node.all) {
      const r = evalNode(child, content, compiled);
      if (!r) return null;
      hits.push(...r);
    }
    return hits;
  }
  return null;
}

function loadRules(rulesDir) {
  const rules = [];
  const warnings = [];
  for (const entry of fs.readdirSync(rulesDir).sort()) {
    if (!entry.endsWith(".yml") && !entry.endsWith(".yaml")) continue;
    const full = path.join(rulesDir, entry);
    let doc;
    try {
      doc = yaml.load(fs.readFileSync(full, "utf-8"));
    } catch (e) {
      warnings.push({ rule: entry, reason: `yaml parse: ${e.message}` });
      continue;
    }
    if (!doc || doc.language !== "Lean" || !doc.id || !doc.rule) continue;
    rules.push({ file: entry, ...doc });
  }
  return { rules, warnings };
}

function walkLean(targets) {
  const files = [];
  const visit = (p) => {
    const st = fs.statSync(p);
    if (st.isDirectory()) {
      for (const e of fs.readdirSync(p).sort()) {
        if (e === "node_modules" || e === ".git" || e === "dist" || e === ".lake" || e === "build") continue;
        visit(path.join(p, e));
      }
    } else if (p.endsWith(".lean") || targets.includes(p)) {
      // Explicit file targets are scanned whatever the extension (lint
      // fixtures may deliberately carry broken Lean and a non-.lean name
      // so editors and LSPs never elaborate them).
      files.push(p);
    }
  };
  for (const t of targets) visit(t);
  return files;
}

function globToRegExp(globPattern) {
  let out = "^";
  const g = String(globPattern).replace(/\\/g, "/");
  for (let i = 0; i < g.length; i++) {
    if (g[i] === "*" && g[i + 1] === "*") {
      if (g[i + 2] === "/") {
        out += "(?:.*/)?";
        i += 2;
      } else {
        out += ".*";
        i += 1;
      }
    } else if (g[i] === "*") {
      out += "[^/]*";
    } else if (g[i] === "?") {
      out += "[^/]";
    } else if (".+^${}()|[]\\".includes(g[i])) {
      out += "\\" + g[i];
    } else {
      out += g[i];
    }
  }
  out += "$";
  return new RegExp(out);
}

function fileMatchesRulePaths(filePath, rule) {
  if (!Array.isArray(rule.paths) || rule.paths.length === 0) return true;
  const norm = path.resolve(filePath).replace(/\\/g, "/");
  const rel = String(filePath).replace(/\\/g, "/");
  return rule.paths.some((pat) => {
    const re = globToRegExp(pat);
    return re.test(norm) || re.test(rel);
  });
}

function ruleMatchesProfile(rule, profile) {
  if (profile === "all") return true;
  const eff = profile === "core" ? "default" : profile;
  if (!Array.isArray(rule.profiles) || rule.profiles.length === 0) return true;
  if (eff === "default") return false;
  const profiles = rule.profiles.map((p) => String(p).toLowerCase());
  if (eff === "sair") return profiles.includes("sair") || profiles.includes("kernel");
  return profiles.includes(eff);
}

export function runScan({
  rulesDir,
  rulesDirs,
  targets,
  minSeverity = "warning",
  config = null,
  profile = undefined,
}) {
  const cfgPath = config ?? findConfig(targets[0] ?? ".");
  const cfg = cfgPath ? parseToml(fs.readFileSync(cfgPath, "utf-8")) : null;
  const cfgDir = cfgPath ? path.dirname(cfgPath) : ".";
  const rulesCfgProfile =
    typeof cfg?.rules?.profile === "string" && cfg.rules.profile.trim().length > 0
      ? cfg.rules.profile.trim()
      : undefined;
  const defaultCfgProfile =
    typeof cfg?.profile?.default === "string" && cfg.profile.default.trim().length > 0
      ? cfg.profile.default.trim()
      : undefined;
  const effectiveProfile =
    profile !== undefined && profile !== null ? profile : (rulesCfgProfile ?? defaultCfgProfile ?? "default");
  const normalizedProfile = String(effectiveProfile || "default").toLowerCase();
  if (!VALID_PROFILES.has(normalizedProfile)) {
    throw new CliUsageError(`unknown profile: ${effectiveProfile} (expected core|default|kernel|sair|fluid-pde|p2m|all)`);
  }
  const dirs =
    rulesDirs ??
    (rulesDir ? [rulesDir] : fs.existsSync(DEFAULT_RULES_DIR) ? [DEFAULT_RULES_DIR] : []);
  const rules = [];
  const warnings = [];
  for (const d of dirs) {
    const r = loadRules(d);
    rules.push(...r.rules.filter((rule) => ruleMatchesProfile(rule, normalizedProfile)));
    warnings.push(...r.warnings);
  }
  if (cfg) for (const d of cfg.rules?.extra_dirs ?? []) {
    const full = path.resolve(cfgDir, d);
    if (fs.existsSync(full)) {
      const r = loadRules(full);
      rules.push(...r.rules.filter((rule) => ruleMatchesProfile(rule, normalizedProfile)));
      warnings.push(...r.warnings);
    }
  }
  const compileCache = new Map();
  const compiled = (pattern) => {
    if (!compileCache.has(pattern)) {
      try { compileCache.set(pattern, toJsRegex(pattern)); }
      catch { compileCache.set(pattern, null); }
    }
    return compileCache.get(pattern);
  };
  const compileWarnRules = [];
  const findings = [];
  const files = walkLean(targets);
  for (const file of files) {
    const content = fs.readFileSync(file, "utf-8");
    // `scope: any` opts a rule into raw text (prose rules); default is code.
    const codeContent = maskLeanNonCode(content);
    if (cfg) {
      const floor = SEVERITY_ORDER[minSeverity] ?? 2;
      for (const f of checkArchitecture(file, content, codeContent, cfg, cfgDir)) {
        if ((SEVERITY_ORDER[f.severity] ?? 2) >= floor) findings.push({ file, ...f });
      }
    }
    let proofSpans;
    for (const rule of rules) {
      if (!fileMatchesRulePaths(file, rule)) continue;
      const haystack = rule.scope === "any" ? content : codeContent;
      let firstLine = 1;
      let matched = null;
      try {
        if (rule.scope === "theorem-proof") {
          proofSpans ??= theoremProofs(codeContent);
          const proof = proofSpans.find((span) => evalNode(rule.rule, span.text, compiled));
          if (!proof) continue;
          matched = true;
          firstLine = proof.line;
        } else {
          matched = evalNode(rule.rule, haystack, compiled);
        }
      } catch (e) {
        warnings.push({ rule: rule.id, reason: `eval: ${e.message}` });
        continue;
      }
      if (!matched) continue;
      const floor = SEVERITY_ORDER[minSeverity] ?? 2;
      if ((SEVERITY_ORDER[rule.severity] ?? 2) < floor) continue;
      // First match position -> line number.
      let line = firstLine;
      const firstPattern = Array.isArray(matched) ? matched[0] : null;
      const re = typeof firstPattern === "string" ? compiled(firstPattern) : null;
      if (re) {
        re.lastIndex = 0;
        const m = re.exec(haystack);
        if (m) line = haystack.slice(0, m.index).split("\n").length;
      }
      findings.push({
        file,
        line,
        ruleId: rule.id,
        severity: rule.severity,
        message: typeof rule.message === "string" ? rule.message : (rule.message?.trim?.() ?? rule.id),
      });
    }
  }
  for (const r of rules) {
    // compile check: any regex that fails toJsRegex lands here lazily;
    // report rules where any regex failed to compile
    const patterns = [];
    const collect = (n) => {
      if (typeof n === "string") patterns.push(n);
      else if (n?.regex !== undefined) patterns.push(n.regex);
      for (const k of ["any", "all"]) if (Array.isArray(n?.[k])) n[k].forEach(collect);
    };
    collect(r.rule);
    if (patterns.length > 0 && patterns.some((p) => compiled(p) === null)) {
      compileWarnRules.push(r.id);
    }
  }
  findings.sort((a, b) => a.file.localeCompare(b.file) || a.line - b.line || a.ruleId.localeCompare(b.ruleId));
  return {
    profile: normalizedProfile,
    findings,
    warnings,
    compileWarnRules,
    ruleCount: rules.length,
    fileCount: files.length,
  };
}

function main() {
  let opts;
  try {
    opts = parseArgs(process.argv.slice(2));
  } catch (err) {
    if (err instanceof CliUsageError) {
      console.error(err.message);
      process.exitCode = 2;
      return;
    }
    throw err;
  }
  if (opts.help) {
    console.log(USAGE_LINE);
    return;
  }
  const rulesDirs = opts.rulesDirs.length > 0 ? opts.rulesDirs : [DEFAULT_RULES_DIR];
  for (const rulesDir of rulesDirs) if (!fs.existsSync(rulesDir)) {
    console.error(`rules directory not found: ${rulesDir}`);
    process.exitCode = 2;
    return;
  }
  const targets = opts.targets.length > 0 ? opts.targets : ["."];
  for (const t of targets) {
    if (!fs.existsSync(t)) {
      console.error(`target not found: ${t}`);
      process.exitCode = 2;
      return;
    }
  }
  const { profile, findings, warnings, compileWarnRules, ruleCount, fileCount } = runScan({
    rulesDirs,
    targets,
    minSeverity: opts.minSeverity,
    config: opts.config,
    profile: opts.profileExplicit ? opts.profile : undefined,
  });
  if (opts.json) {
    console.log(JSON.stringify({ profile, ruleCount, fileCount, findings, warnings, compileWarnRules }, null, 2));
  } else {
    for (const f of findings) {
      console.log(`${f.file}:${f.line} ${f.severity} [${f.ruleId}] ${f.message.split("\n")[0]}`);
    }
    console.error(`lean-rules (${profile}): ${ruleCount} rules over ${fileCount} file(s); ${findings.length} finding(s)`);
    for (const w of warnings) console.error(`  warning: ${w.rule}: ${w.reason}`);
    for (const r of compileWarnRules) console.error(`  RULE_COMPILE_WARNING: ${r} (pattern not JS-compatible)`);
  }
  // exitCode, not process.exit(): exiting immediately drops whatever stdout
  // has not yet drained into a pipe, truncating large --json reports.
  process.exitCode = findings.length > 0 ? 1 : 0;
}

if (process.argv[1] && fs.existsSync(process.argv[1]) &&
    fs.realpathSync(process.argv[1]) === fileURLToPath(import.meta.url)) {
  main();
}
