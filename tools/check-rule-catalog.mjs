// tools/check-rule-catalog.mjs
// Parity gate between rules/*.yml and rules/rule-catalog.v1.json.
//
// Every rule YAML must be loadable by bin/lean-rules.js and have exactly one
// catalog entry; every catalog entry must name an existing rule YAML. The
// loader silently skips a YAML whose `language` is not exactly "Lean" or that
// lacks `id` or `rule`, so those conditions are errors here rather than a
// rule that quietly never runs.
//
// Usage: node tools/check-rule-catalog.mjs [--rules <dir>] [--catalog <path>] [--json]
// Exit codes: 0 = parity holds, 1 = parity errors, 2 = usage error.

import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import yaml from "js-yaml";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
export const DEFAULT_RULES_DIR = path.resolve(__dirname, "../rules");
export const CATALOG_FILE = "rule-catalog.v1.json";
export const CATALOG_SCHEMA = "lean-rules-catalog.v1";

const ENTRY_FIELDS = [
  "rule_id",
  "file",
  "family",
  "canonical_concept",
  "severity_default",
  "confidence",
  "status",
];
const VALID_FAMILIES = new Set(["reliability", "maintainability", "performance", "security"]);
const VALID_SEVERITIES = new Set(["hint", "info", "warning", "error"]);
const VALID_CONFIDENCE = new Set(["low", "medium", "high"]);
const VALID_STATUS = new Set(["experimental", "active", "deprecated"]);

function loadRuleFiles(rulesDir, errors) {
  const rules = [];
  for (const name of fs.readdirSync(rulesDir).sort()) {
    if (!name.endsWith(".yml") && !name.endsWith(".yaml")) continue;
    let doc;
    try {
      doc = yaml.load(fs.readFileSync(path.join(rulesDir, name), "utf-8"));
    } catch (e) {
      errors.push(`${name}: YAML parse error: ${e.message.split("\n")[0]}`);
      continue;
    }
    if (!doc || typeof doc !== "object" || Array.isArray(doc)) {
      errors.push(`${name}: YAML root must be a mapping`);
      continue;
    }
    if (typeof doc.id !== "string" || doc.id.trim() === "") {
      errors.push(`${name}: missing 'id' (lean-rules would skip this file)`);
      continue;
    }
    if (doc.language !== "Lean") {
      errors.push(`${name}: language must be exactly 'Lean', got '${doc.language}' (lean-rules would skip this file)`);
    }
    if (!doc.rule || typeof doc.rule !== "object") {
      errors.push(`${name}: missing 'rule' map (lean-rules would skip this file)`);
    }
    if (!VALID_SEVERITIES.has(doc.severity)) {
      errors.push(`${name}: invalid severity '${doc.severity}'`);
    }
    if (typeof doc.message !== "string" || doc.message.trim() === "") {
      errors.push(`${name}: missing 'message'`);
    }
    rules.push({ file: name, id: doc.id, severity: doc.severity });
  }
  return rules;
}

function loadCatalog(catalogPath, errors) {
  if (!fs.existsSync(catalogPath)) {
    errors.push(`${path.basename(catalogPath)}: catalog file is missing`);
    return null;
  }
  let catalog;
  try {
    catalog = JSON.parse(fs.readFileSync(catalogPath, "utf-8"));
  } catch (e) {
    errors.push(`${path.basename(catalogPath)}: invalid JSON: ${e.message}`);
    return null;
  }
  if (catalog?.schema !== CATALOG_SCHEMA) {
    errors.push(`catalog schema must be '${CATALOG_SCHEMA}', got '${catalog?.schema}'`);
  }
  if (catalog?.engine !== "lean-rules") {
    errors.push(`catalog engine must be 'lean-rules', got '${catalog?.engine}'`);
  }
  if (!Array.isArray(catalog?.entries)) {
    errors.push("catalog 'entries' must be an array");
    return null;
  }
  return catalog.entries;
}

function checkEntry(entry, index, errors) {
  const where = `entries[${index}]${typeof entry?.rule_id === "string" ? ` (${entry.rule_id})` : ""}`;
  if (!entry || typeof entry !== "object" || Array.isArray(entry)) {
    errors.push(`${where}: entry must be an object`);
    return false;
  }
  for (const key of Object.keys(entry)) {
    if (!ENTRY_FIELDS.includes(key)) errors.push(`${where}: unknown field '${key}'`);
  }
  let complete = true;
  for (const field of ENTRY_FIELDS) {
    if (typeof entry[field] !== "string" || entry[field].trim() === "") {
      errors.push(`${where}: missing required field '${field}'`);
      complete = false;
    }
  }
  if (!complete) return false;
  if (!VALID_FAMILIES.has(entry.family)) errors.push(`${where}: invalid family '${entry.family}'`);
  if (!VALID_SEVERITIES.has(entry.severity_default)) {
    errors.push(`${where}: invalid severity_default '${entry.severity_default}'`);
  }
  if (!VALID_CONFIDENCE.has(entry.confidence)) errors.push(`${where}: invalid confidence '${entry.confidence}'`);
  if (!VALID_STATUS.has(entry.status)) errors.push(`${where}: invalid status '${entry.status}'`);
  return true;
}

export function checkRuleCatalog({ rulesDir = DEFAULT_RULES_DIR, catalogPath } = {}) {
  const resolvedRules = path.resolve(rulesDir);
  const resolvedCatalog = path.resolve(catalogPath ?? path.join(resolvedRules, CATALOG_FILE));
  const errors = [];
  if (!fs.existsSync(resolvedRules) || !fs.statSync(resolvedRules).isDirectory()) {
    return { ok: false, errors: [`rules directory not found: ${resolvedRules}`], ruleCount: 0, entryCount: 0 };
  }
  const rules = loadRuleFiles(resolvedRules, errors);
  const entries = loadCatalog(resolvedCatalog, errors) ?? [];

  const byId = new Map();
  const byFile = new Map();
  const activeConcepts = new Map();
  entries.forEach((entry, index) => {
    if (!checkEntry(entry, index, errors)) return;
    if (byId.has(entry.rule_id)) errors.push(`duplicate catalog rule_id '${entry.rule_id}'`);
    else byId.set(entry.rule_id, entry);
    if (byFile.has(entry.file)) errors.push(`duplicate catalog file '${entry.file}'`);
    else byFile.set(entry.file, entry);
    if (entry.status === "active") {
      const prev = activeConcepts.get(entry.canonical_concept);
      if (prev) {
        errors.push(`active rules '${prev}' and '${entry.rule_id}' share canonical_concept '${entry.canonical_concept}'`);
      } else {
        activeConcepts.set(entry.canonical_concept, entry.rule_id);
      }
    }
  });

  const seenIds = new Set();
  for (const rule of rules) {
    if (seenIds.has(rule.id)) errors.push(`${rule.file}: duplicate rule id '${rule.id}'`);
    seenIds.add(rule.id);
    const entry = byId.get(rule.id);
    if (!entry) {
      errors.push(`${rule.file}: rule '${rule.id}' has no catalog entry`);
      continue;
    }
    if (entry.file !== rule.file) {
      errors.push(`catalog entry '${rule.id}' names file '${entry.file}', but the rule lives in '${rule.file}'`);
    }
    if (VALID_SEVERITIES.has(rule.severity) && entry.severity_default !== rule.severity) {
      errors.push(
        `catalog entry '${rule.id}' severity_default '${entry.severity_default}' != YAML severity '${rule.severity}'`,
      );
    }
  }
  for (const entry of byId.values()) {
    if (!seenIds.has(entry.rule_id)) {
      errors.push(`catalog entry '${entry.rule_id}' has no rule YAML (expected rules/${entry.file})`);
    }
  }

  return { ok: errors.length === 0, errors, ruleCount: rules.length, entryCount: entries.length };
}

export function parseCatalogArgs(argv) {
  const opts = { rulesDir: DEFAULT_RULES_DIR, catalogPath: undefined, json: false };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    const eq = a.indexOf("=");
    const flag = a.startsWith("--") && eq >= 0 ? a.slice(0, eq) : a;
    const inline = a.startsWith("--") && eq >= 0 ? a.slice(eq + 1) : undefined;
    if (flag === "--json") {
      opts.json = true;
    } else if (flag === "--rules" || flag === "--catalog") {
      const value = inline ?? argv[++i];
      if (!value) throw new Error(`missing value for ${flag}`);
      if (flag === "--rules") opts.rulesDir = value;
      else opts.catalogPath = value;
    } else {
      throw new Error(`unknown argument: ${a}`);
    }
  }
  return opts;
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  let opts;
  try {
    opts = parseCatalogArgs(process.argv.slice(2));
  } catch (e) {
    console.error(e.message);
    console.error("usage: check-rule-catalog [--rules <dir>] [--catalog <path>] [--json]");
    process.exit(2);
  }
  const result = checkRuleCatalog(opts);
  if (opts.json) {
    console.log(JSON.stringify(result, null, 2));
  } else if (result.ok) {
    console.log(`rule catalog OK: ${result.entryCount} entries == ${result.ruleCount} rule files`);
  } else {
    for (const err of result.errors) console.error(`ERROR: ${err}`);
    console.error(`rule catalog FAILED: ${result.errors.length} error(s)`);
  }
  process.exit(result.ok ? 0 : 1);
}
