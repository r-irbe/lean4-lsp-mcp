import { createHash } from "node:crypto";
import { spawn, spawnSync, type ChildProcess } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { fileURLToPath } from "node:url";
import { isDeepStrictEqual } from "node:util";

export const SUPEROPT_REPLAY_SYMBOL = "superopt_square_replay";
export const SUPEROPT_DISCOVERY_SYMBOL = "superopt_discovery_replay";
export const SUPEROPT_REPLAY_LEAN_VERSION = "4.33.1";
export const DISCOVERY_SCHEMA_VERSION = "lean-kernel-superopt.discovery.v1";

const MAX_SUPEROPT_CLI_OUTPUT_BYTES = 4 * 1024 * 1024;
const RESERVED_LEAN_VAR_NAMES = new Set([
  "_",
  "sorry", "admit", "by", "let", "fun", "def", "theorem", "lemma", "axiom",
  "opaque", "import", "set_option", "where", "in", "if", "then", "else",
  "match", "with", "do", "return", "for", "pure", "show", "from", "open",
  "section", "namespace", "end", "variable", "universe", "mutual", "private",
  "protected", "public", "scoped", "noncomputable", "partial", "unsafe",
  "Nat", "Int", "Bool", "Prop", "Type", "Sort", "true", "false",
  "native_decide", "bv_decide",
]);

const unary = new Set(["Nat.succ", "Nat.pred"]);
const binary = new Set([
  "Nat.add", "Nat.sub", "Nat.mul", "Nat.div", "Nat.mod", "Nat.min", "Nat.max",
  "Nat.pow", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
]);
const digest = (text: string): string => createHash("sha256").update(text).digest("hex");

type Term = string | { op: string; operands: Term[] };

function parseNat(text: string): Term {
  const tokens = text.match(/[()]|[^\s()]+/g) ?? [];
  if (tokens.length > 4096) throw new Error("Unsupported square operand size");
  let index = 0;
  const parse = (depth: number): Term => {
    if (depth > 48) throw new Error("Unsupported square operand depth");
    const token = tokens[index++];
    if (token && /^(?:0|[1-9][0-9]{0,2047})$/.test(token)) return token;
    if (token !== "(") throw new Error("Expected a Nat literal or arithmetic application");
    const op = tokens[index++];
    const arity = unary.has(op) ? 1 : binary.has(op) ? 2 : 0;
    if (!arity) throw new Error("Unsupported square operand operator");
    const operands = Array.from({ length: arity }, () => parse(depth + 1));
    if (tokens[index++] !== ")") throw new Error("Invalid arithmetic application arity");
    return { op, operands };
  };
  const term = parse(0);
  if (index !== tokens.length) throw new Error("Unexpected text after square operand");
  return term;
}

function render(term: Term): string {
  return typeof term === "string"
    ? term
    : `(${term.op} ${term.operands.map(render).join(" ")})`;
}

function record(value: unknown): Record<string, unknown> {
  if (value === null || typeof value !== "object" || Array.isArray(value)) {
    throw new Error("Expected an object in the superoptimizer proposal");
  }
  return value as Record<string, unknown>;
}

type Expr = { kind: unknown; children: unknown; name?: unknown; literal?: unknown };

function exprId(value: unknown): number {
  if (typeof value !== "number" || !Number.isInteger(value) || value < 0 || value > 0xffffffff) {
    throw new Error("Invalid export expression ID");
  }
  return value;
}

function decimal(value: unknown): string | undefined {
  return typeof value === "string" && /^[0-9]{1,2048}$/.test(value)
    ? value.replace(/^0+(?=[0-9])/, "") : undefined;
}

function lowerRoot(nodes: Map<number, Expr>, root: number): string {
  const get = (id: number) => {
    const node = nodes.get(id);
    if (!node || !Array.isArray(node.children)) throw new Error("Missing or malformed export expression");
    return { ...node, children: node.children.map(exprId) };
  };
  const name = (id: number) => {
    const node = get(id);
    return node.kind === "const" && node.children.length === 0 ? node.name : undefined;
  };
  const numeral = (id: number) => {
    const node = get(id);
    return node.kind === "natVal" && node.children.length === 0 ? decimal(node.literal) : undefined;
  };
  const spine = (id: number) => {
    const args: number[] = [];
    let node = get(id);
    while (node.kind === "app") {
      if (args.length >= 3 || node.children.length !== 2) throw new Error("Unsupported export application");
      const [head, arg] = node.children;
      args.unshift(arg);
      id = head;
      node = get(id);
    }
    return { operator: name(id), args };
  };
  let remaining = 4096;
  const lower = (id: number, depth: number): string => {
    if (--remaining < 0 || depth > 48) throw new Error("Unsupported export root complexity");
    const literal = numeral(id);
    if (literal !== undefined) return literal;
    const { operator, args } = spine(id);
    if (operator === "Nat.zero" && args.length === 0) return "0";
    if (operator === "OfNat.ofNat" && args.length === 3 && name(args[0]) === "Nat") {
      const instance = spine(args[2]);
      const value = numeral(args[1]);
      if (instance.operator === "instOfNatNat" && instance.args.length === 1
          && value !== undefined && value === numeral(instance.args[0])) return value;
    }
    const arity = typeof operator === "string" && unary.has(operator) ? 1
      : typeof operator === "string" && binary.has(operator) ? 2 : 0;
    if (!arity || args.length !== arity) throw new Error("Unsupported arithmetic export root");
    const term = `(${operator} ${args.map(arg => lower(arg, depth + 1)).join(" ")})`;
    if (term.length > 65536) throw new Error("Unsupported export root size");
    return term;
  };
  return lower(root, 0);
}

function boundedText(value: unknown, label: string, limit: number): string {
  if (typeof value !== "string" || Buffer.byteLength(value) > limit) {
    throw new Error(`Missing or oversized ${label}`);
  }
  return value;
}

function insert<T>(map: Map<number, T>, id: number, value: T): void {
  if (map.has(id)) throw new Error("Duplicate export record ID");
  map.set(id, value);
}

function checkExport(text: string, entry: string, expectedRoot: number, oldTerm: string): void {
  const names = new Map<number, string>([[0, ""]]);
  const expressions = new Map<number, Expr>();
  let found = false;
  const lines = text.trimEnd().split("\n");
  const meta = record(record(JSON.parse(lines.shift() ?? "")).meta);
  if (record(meta.lean).version !== SUPEROPT_REPLAY_LEAN_VERSION
      || record(meta.exporter).version !== "3.1.0" || record(meta.format).version !== "3.1.0") {
    throw new Error("Unsupported raw export version");
  }
  for (const line of lines) {
    const row = record(JSON.parse(line));
    if (row.in !== undefined) {
      const value = record(row.str ?? row.num);
      const parent = names.get(exprId(value.pre));
      if (parent === undefined) throw new Error("Missing export name prefix");
      const label = value.str ?? value.i;
      if (typeof label !== "string" && !Number.isSafeInteger(label)) throw new Error("Invalid export name");
      insert(names, exprId(row.in), parent ? `${parent}.${label}` : String(label));
    } else if (row.ie !== undefined) {
      let node: Expr = { kind: "unknown", children: [] };
      if (row.app !== undefined) {
        const app = record(row.app);
        node = { kind: "app", children: [app.fn, app.arg] };
      } else if (row.const !== undefined) {
        node = { kind: "const", children: [], name: names.get(exprId(record(row.const).name)) };
      } else if (row.natVal !== undefined) {
        node = { kind: "natVal", children: [], literal: row.natVal };
      }
      insert(expressions, exprId(row.ie), node);
    } else if (row.def !== undefined) {
      const definition = record(row.def);
      if (names.get(exprId(definition.name)) === entry) {
        if (found || exprId(definition.value) !== expectedRoot) throw new Error("Raw export declaration root mismatch");
        found = true;
      }
    }
  }
  if (!found || lowerRoot(expressions, expectedRoot) !== oldTerm) {
    throw new Error("Raw export root disagrees with the proposal expression");
  }
}

function checkIREvidence(
  value: unknown,
  proposal: Record<string, unknown>,
  oldTerm: string,
  allowedRootRoles: Set<string> = new Set(["decl-body"]),
) {
  const evidence = record(value);
  const bundleText = boundedText(evidence.bundleJson, "canonical IR bundle", 512 * 1024);
  const bundleSha256 = digest(bundleText);
  if (proposal.ir_bundle_sha256 !== bundleSha256) throw new Error("IR bundle digest mismatch");
  const bundle = record(JSON.parse(bundleText));
  if (bundle.schema_version !== "lean-analyzer.superopt-ir.v1"
      || typeof bundle.root_role !== "string" || !allowedRootRoles.has(bundle.root_role)
      || bundle.unresolved_bvar_count !== 0 || typeof bundle.entry_decl !== "string"
      || bundle.entry_decl !== proposal.entry_decl) {
    throw new Error("Unsupported IR schema, entry, or root role");
  }
  const stamp = record(bundle.provenance);
  const source = boundedText(evidence.source, "IR source", 512 * 1024);
  const config = boundedText(evidence.config, "IR configuration", 64 * 1024);
  const rawExport = boundedText(evidence.exportNdjson, "raw export", 2 * 1024 * 1024);
  if (stamp.source_sha256 !== digest(source) || stamp.export_sha256 !== digest(rawExport)
      || stamp.config_sha256 !== digest(config) || stamp.exporter_version !== "3.1.0"
      || stamp.lean_version !== SUPEROPT_REPLAY_LEAN_VERSION) {
    throw new Error("IR provenance digest or version mismatch");
  }
  const root = exprId(bundle.root_expr_id);
  const nodes = new Map<number, Expr>();
  if (!Array.isArray(bundle.subdag_nodes) || bundle.subdag_nodes.length > 4096) {
    throw new Error("Missing or oversized IR sub-DAG");
  }
  for (const raw of bundle.subdag_nodes) {
    const node = record(raw);
    insert(nodes, exprId(node.id), { kind: node.kind, children: node.children,
      name: node.const_name, literal: node.nat_val });
  }
  if (lowerRoot(nodes, root) !== oldTerm) throw new Error("IR root disagrees with the proposal expression");
  checkExport(rawExport, bundle.entry_decl, root, oldTerm);
  return { bundleSha256, rootExprId: root };
}

export function prepareSuperoptReplay(value: unknown, irEvidence?: unknown): {
  leanSource: string;
  traceDigest: string;
  candidateSourceDigest: string;
  direction: "pow_to_mul" | "mul_to_pow";
  ir?: { bundleSha256: string; rootExprId: number };
} {
  const proposal = record(value);
  if (proposal.schema_version !== "lean-kernel-superopt.proposal.v1") {
    throw new Error("Unsupported superoptimizer proposal schema");
  }
  const trace = record(proposal.rewrite_trace);
  const step = Array.isArray(trace.steps) && trace.steps.length === 1 ? trace.steps[0] : undefined;
  const forward = step === "L||\u2192#0";
  if (trace.format !== "compact-v1" || (!forward && step !== "R||\u2192#0")) {
    throw new Error("Unsupported compact square certificate");
  }
  const traceDigest = digest(`compact-v1\n${step}`);
  if (trace.digest !== traceDigest) throw new Error("Compact certificate digest mismatch");

  const source = proposal.candidate_lean_source;
  if (typeof source !== "string" || Buffer.byteLength(source) > 65536) {
    throw new Error("Missing or oversized candidate source");
  }
  const parts = /^import Init\n\ndef candidate : Nat := ([^\n]+)\ntheorem candidate_replay : ([^\n]+) = candidate := ([^\n]+)\n$/.exec(source);
  if (!parts) throw new Error("Unsupported square candidate source");
  const [, newText, oldText] = parts;
  const power = parseNat(forward ? oldText : newText);
  const product = parseNat(forward ? newText : oldText);
  if (typeof power === "string" || power.op !== "Nat.pow" || power.operands[1] !== "2"
      || typeof product === "string" || product.op !== "Nat.mul") {
    throw new Error("Certificate endpoints do not describe a square");
  }
  const base = render(power.operands[0]);
  if (product.operands.some(term => render(term) !== base)) {
    throw new Error("Square endpoints use different operands");
  }
  const oldTerm = forward ? render(power) : render(product);
  const newTerm = forward ? render(product) : render(power);
  const proof = forward ? `Nat.pow_two ${base}` : `(Nat.pow_two ${base}).symm`;
  const canonical = `import Init\n\ndef candidate : Nat := ${newTerm}\n`
    + `theorem candidate_replay : ${oldTerm} = candidate := ${proof}\n`;
  if (source !== canonical) throw new Error("Candidate source differs from the certified square");
  const ir = irEvidence === undefined ? undefined : checkIREvidence(irEvidence, proposal, oldTerm);
  const checkedSide = forward ? "L" : "R";
  const leanSource = "import ProofReplay.CompactReplay\n"
    + "set_option warningAsError true\nset_option autoImplicit false\n"
    + `theorem ${SUPEROPT_REPLAY_SYMBOL} : ${oldTerm} = ${newTerm} := by\n`
    + `  compact_replay "${checkedSide}||\u2192#0" [Nat.pow_two]\n`
    + `#print axioms ${SUPEROPT_REPLAY_SYMBOL}\n`;
  return {
    leanSource, traceDigest, candidateSourceDigest: digest(source),
    direction: forward ? "pow_to_mul" : "mul_to_pow", ir,
  };
}

function isSafeNatVar(token: string): boolean {
  return (
    token !== "_" &&
    /^[A-Za-z_][A-Za-z0-9_']{0,63}$/.test(token) &&
    !RESERVED_LEAN_VAR_NAMES.has(token) &&
    !unary.has(token) &&
    !binary.has(token)
  );
}

function parseNatTokensWithVars(
  tokens: string[],
  startIndex: number,
  depth: number,
  varsOut: Set<string>,
): { term: Term; nextIndex: number } {
  if (depth > 48) throw new Error("Unsupported discovery term depth");
  let index = startIndex;
  const token = tokens[index++];
  if (token && /^(?:0|[1-9][0-9]{0,2047})$/.test(token)) {
    return { term: token, nextIndex: index };
  }
  if (token && isSafeNatVar(token)) {
    varsOut.add(token);
    return { term: token, nextIndex: index };
  }
  if (token !== "(") throw new Error("Expected a Nat literal, variable, or arithmetic application");
  const op = tokens[index++];
  const arity = unary.has(op) ? 1 : binary.has(op) ? 2 : 0;
  if (!arity) throw new Error("Unsupported discovery term operator");
  const operands: Term[] = [];
  for (let i = 0; i < arity; i++) {
    const child = parseNatTokensWithVars(tokens, index, depth + 1, varsOut);
    operands.push(child.term);
    index = child.nextIndex;
  }
  if (tokens[index++] !== ")") throw new Error("Invalid discovery arithmetic application arity");
  return { term: { op, operands }, nextIndex: index };
}

function parseNatWithVars(text: string, label: string): { term: Term; vars: string[] } {
  if (typeof text !== "string" || text.length === 0 || Buffer.byteLength(text) > 65536) {
    throw new Error(`Missing or oversized ${label}`);
  }
  const tokens = text.match(/[()]|[^\s()]+/g) ?? [];
  if (tokens.length === 0 || tokens.length > 4096) {
    throw new Error(`Unsupported ${label} size`);
  }
  const vars = new Set<string>();
  const parsed = parseNatTokensWithVars(tokens, 0, 0, vars);
  if (parsed.nextIndex !== tokens.length) {
    throw new Error(`Unexpected text after ${label}`);
  }
  return { term: parsed.term, vars: [...vars].sort() };
}

function validateDiscoveryRule(raw: unknown, allowedVars: Set<string>): string {
  if (typeof raw !== "string" || raw.length === 0 || Buffer.byteLength(raw) > 4096) {
    throw new Error("Missing or oversized discovery rule");
  }
  if (/[\r\n;"`#\/\\]|:=/.test(raw) || raw.trim() !== raw) {
    throw new Error("Disallowed characters in discovery rule");
  }
  if (/\b(?:sorry|admit|Lean\.ofReduceBool|native_decide|bv_decide|unsafe|axiom|theorem|def|by|opaque)\b/.test(raw)) {
    throw new Error("Disallowed token in discovery rule");
  }
  let core = raw;
  if (core.startsWith("(") && core.endsWith(".symm)")) {
    core = core.slice(1, -".symm)".length);
  } else if (core.endsWith(".symm")) {
    core = core.slice(0, -".symm".length);
  }
  const lemmaNameRe = /^@?Nat(?:\.[A-Za-z_][A-Za-z0-9_']*)+$/;
  if (lemmaNameRe.test(core)) {
    return raw;
  }
  if (!core.startsWith("(") || !core.endsWith(")")) {
    throw new Error("Unsupported discovery rule expression");
  }
  const inner = core.slice(1, -1);
  const tokens = inner.match(/[()]|[^\s()]+/g) ?? [];
  if (tokens.length === 0 || tokens.length > 4096) {
    throw new Error("Invalid discovery rule arguments");
  }
  const lemma = tokens[0];
  if (!lemma || !lemmaNameRe.test(lemma)) {
    throw new Error("Unsupported discovery rule lemma");
  }
  let idx = 1;
  let argCount = 0;
  const ruleVars = new Set<string>();
  while (idx < tokens.length) {
    const parsed = parseNatTokensWithVars(tokens, idx, 0, ruleVars);
    idx = parsed.nextIndex;
    argCount++;
    if (argCount > 16) throw new Error("Too many arguments in discovery rule");
  }
  if (argCount === 0) {
    throw new Error("Expected rule arguments inside parenthesized lemma");
  }
  for (const v of ruleVars) {
    if (!allowedVars.has(v)) {
      throw new Error(`Discovery rule references unbound variable: ${v}`);
    }
  }
  return raw;
}

export interface PreparedDiscoveryReplay {
  leanSource: string;
  symbol: string;
  traceDigest: string;
  candidateSourceDigest: string | null;
  improved: boolean;
  stepCount: number;
  oldTerm: string;
  newTerm: string;
  ir?: { bundleSha256: string; rootExprId: number };
}

export function prepareDiscoveryReplay(value: unknown, irEvidence?: unknown): PreparedDiscoveryReplay {
  const discovery = record(value);
  if (discovery.schema_version !== DISCOVERY_SCHEMA_VERSION) {
    throw new Error("Unsupported discovery replay schema");
  }
  if (typeof discovery.entry_decl !== "string" || discovery.entry_decl.trim().length === 0 || discovery.entry_decl.length > 512) {
    throw new Error("Missing or invalid discovery entry_decl");
  }
  const oldParsed = parseNatWithVars(discovery.old_term as string, "old_term");
  const newParsed = parseNatWithVars(discovery.new_term as string, "new_term");
  const oldVarSet = new Set(oldParsed.vars);
  for (const v of newParsed.vars) {
    if (!oldVarSet.has(v)) {
      throw new Error(`Discovery new_term introduces unbound variable: ${v}`);
    }
  }
  const oldTerm = render(oldParsed.term);
  const newTerm = render(newParsed.term);

  const trace = record(discovery.rewrite_trace);
  if (trace.format !== "compact-v1") {
    throw new Error("Unsupported discovery rewrite_trace format");
  }
  if (!Array.isArray(trace.steps) || trace.steps.length > 256) {
    throw new Error("Missing or oversized discovery rewrite_trace steps");
  }
  if (!Array.isArray(trace.rules) || trace.rules.length > 256) {
    throw new Error("Missing or oversized discovery rewrite_trace rules");
  }
  const rules = trace.rules.map((r) => validateDiscoveryRule(r, oldVarSet));
  const steps: string[] = [];
  for (const rawStep of trace.steps) {
    if (typeof rawStep !== "string") {
      throw new Error("Invalid compact-v1 step entry");
    }
    const match = /^(L|R)\|(|[01](?:,[01])*)\|\u2192#([0-9]+)$/.exec(rawStep);
    if (!match) {
      throw new Error("Invalid compact-v1 step format");
    }
    const ruleIdx = Number(match[3]);
    if (!Number.isSafeInteger(ruleIdx) || ruleIdx >= rules.length) {
      throw new Error("Discovery step rule index out of range");
    }
    steps.push(rawStep);
  }
  const tracePayload = steps.length === 0 ? "compact-v1" : `compact-v1\n${steps.join("\n")}`;
  const traceDigest = digest(tracePayload);
  if (trace.digest !== traceDigest) {
    throw new Error("Discovery compact certificate digest mismatch");
  }

  let candidateSourceDigest: string | null = null;
  if (discovery.candidate_lean_source !== undefined && discovery.candidate_lean_source !== null) {
    const candSrc = boundedText(discovery.candidate_lean_source, "candidate_lean_source", 65536);
    if (/\b(?:sorry|admit|Lean\.ofReduceBool|native_decide|bv_decide|unsafe|axiom)\b/.test(candSrc)) {
      throw new Error("Disallowed axiom or tactic in discovery candidate_lean_source");
    }
    candidateSourceDigest = digest(candSrc);
  }

  const ir = irEvidence === undefined
    ? undefined
    : checkIREvidence(irEvidence, discovery, oldTerm, new Set(["decl-body", "closed-computation"]));
  const params = oldParsed.vars.length > 0
    ? " " + oldParsed.vars.map((v) => `(${v} : Nat)`).join(" ")
    : "";
  const certEscaped = steps.join("\\n");
  const rulesRendered = rules.join(", ");
  const leanSource =
    "import ProofReplay.CompactReplay\n" +
    "set_option warningAsError true\n" +
    "set_option autoImplicit false\n" +
    `theorem ${SUPEROPT_DISCOVERY_SYMBOL}${params} : ${oldTerm} = ${newTerm} := by\n` +
    `  compact_replay "${certEscaped}" [${rulesRendered}]\n` +
    `#print axioms ${SUPEROPT_DISCOVERY_SYMBOL}\n`;
  const improved = typeof discovery.improved === "boolean" ? discovery.improved : steps.length > 0;
  return {
    leanSource,
    symbol: SUPEROPT_DISCOVERY_SYMBOL,
    traceDigest,
    candidateSourceDigest,
    improved,
    stepCount: steps.length,
    oldTerm,
    newTerm,
    ir,
  };
}

export type PreparedAnySuperoptReplay =
  | ({
      kind: "proposal.v1";
      symbol: typeof SUPEROPT_REPLAY_SYMBOL;
      leanSource: string;
      traceDigest: string;
      candidateSourceDigest: string;
      direction: "pow_to_mul" | "mul_to_pow";
      ir?: { bundleSha256: string; rootExprId: number };
    })
  | ({ kind: "discovery.v1" } & PreparedDiscoveryReplay);

export function prepareAnySuperoptReplay(value: unknown, irEvidence?: unknown): PreparedAnySuperoptReplay {
  const obj = record(value);
  if (obj.schema_version === DISCOVERY_SCHEMA_VERSION) {
    return { kind: "discovery.v1", ...prepareDiscoveryReplay(obj, irEvidence) };
  }
  const square = prepareSuperoptReplay(obj, irEvidence);
  return { kind: "proposal.v1", symbol: SUPEROPT_REPLAY_SYMBOL, ...square };
}

function isSuperoptCheckout(dir: string): boolean {
  try {
    return (
      fs.statSync(path.join(dir, "superopt", "cli.py")).isFile() &&
      fs.statSync(path.join(dir, "superopt", "ir_adapter.py")).isFile()
    );
  } catch {
    return false;
  }
}

export function resolveSuperoptRoot(explicitRoot?: string): string | null {
  if (explicitRoot !== undefined) {
    const trimmed = explicitRoot.trim();
    if (!trimmed) {
      throw new Error("environment_unavailable: superoptRoot must be a non-empty directory path");
    }
    const resolved = path.resolve(trimmed);
    if (!isSuperoptCheckout(resolved)) {
      throw new Error(`environment_unavailable: invalid superoptRoot (missing superopt/cli.py): ${resolved}`);
    }
    return resolved;
  }

  const envRoot = process.env.LEAN_KERNEL_SUPEROPT_ROOT;
  if (envRoot !== undefined) {
    const trimmed = envRoot.trim();
    if (!trimmed) {
      throw new Error("environment_unavailable: LEAN_KERNEL_SUPEROPT_ROOT is set but empty");
    }
    const resolved = path.resolve(trimmed);
    if (!isSuperoptCheckout(resolved)) {
      throw new Error(`environment_unavailable: invalid LEAN_KERNEL_SUPEROPT_ROOT (missing superopt/cli.py): ${resolved}`);
    }
    return resolved;
  }

  const siblingCandidates = [
    fileURLToPath(new URL("../../lean-kernel-superopt", import.meta.url)),
    fileURLToPath(new URL("../../../lean-kernel-superopt", import.meta.url)),
  ];
  for (const candidate of siblingCandidates) {
    const resolved = path.resolve(candidate);
    if (isSuperoptCheckout(resolved)) {
      return resolved;
    }
  }
  return null;
}

export function discoverSuperoptRoot(explicitRoot?: string, pythonBin?: string): string | null {
  const checkoutRoot = resolveSuperoptRoot(explicitRoot);
  if (checkoutRoot !== null) {
    return checkoutRoot;
  }
  const py = resolveSuperoptPython(pythonBin, null);
  try {
    const probe = spawnSync(
      py,
      [
        "-c",
        "import os, pathlib, sys; raw_cwd = os.getcwd(); real_cwd = os.path.realpath(raw_cwd); sys.path[:] = [p for p in sys.path if p not in ('', '.', raw_cwd) and os.path.realpath(p) != real_cwd]; import superopt.cli; print(pathlib.Path(superopt.cli.__file__).resolve().parents[1])",
      ],
      {
        cwd: os.tmpdir(),
        env: { ...process.env, PYTHONSAFEPATH: "1" },
        encoding: "utf8",
        timeout: 5000,
        stdio: ["ignore", "pipe", "ignore"],
      },
    );
    if (probe.status === 0) {
      const candidate = (probe.stdout ?? "").trim();
      if (candidate) {
        const resolved = path.resolve(candidate);
        if (isSuperoptCheckout(resolved)) {
          return resolved;
        }
      }
    }
  } catch {
    // ignore probe failure
  }
  return null;
}

function findExecutableOnPath(cmd: string): boolean {
  const pathEnv = process.env.PATH || "";
  if (!pathEnv) return false;
  const exts = process.platform === "win32" ? [".exe", ".cmd", ".bat", ""] : [""];
  for (const dir of pathEnv.split(path.delimiter)) {
    if (!dir) continue;
    for (const ext of exts) {
      const full = path.join(dir, cmd + ext);
      try {
        fs.accessSync(full, fs.constants.X_OK);
        if (fs.statSync(full).isFile()) return true;
      } catch {
        // continue
      }
    }
  }
  return false;
}

export function resolveSuperoptPython(explicitPython?: string, superoptRoot?: string | null): string {
  if (explicitPython !== undefined && explicitPython.trim()) {
    return explicitPython.trim();
  }
  const envSuperoptPy = process.env.LEAN_SUPEROPT_PYTHON;
  if (envSuperoptPy !== undefined && envSuperoptPy.trim()) {
    return envSuperoptPy.trim();
  }
  if (superoptRoot) {
    const venvPy = process.platform === "win32"
      ? path.join(superoptRoot, ".venv", "Scripts", "python.exe")
      : path.join(superoptRoot, ".venv", "bin", "python3");
    try {
      if (fs.statSync(venvPy).isFile()) return venvPy;
    } catch {
      // continue
    }
  }
  const envPyBin = process.env.PYTHON_BIN;
  if (envPyBin !== undefined && envPyBin.trim()) {
    return envPyBin.trim();
  }
  if (process.platform === "win32") {
    return findExecutableOnPath("python.exe") ? "python.exe" : "python3.exe";
  }
  if (findExecutableOnPath("python3")) {
    return "python3";
  }
  try {
    if (fs.statSync("/usr/bin/python3").isFile()) return "/usr/bin/python3";
  } catch {
    // continue
  }
  return "python3";
}

function clampCliTimeout(raw: unknown, minMs = 100, maxMs = 120000, fallback = 30000): number {
  const n = Number(raw);
  if (!Number.isFinite(n)) return fallback;
  return Math.max(minMs, Math.min(maxMs, Math.trunc(n)));
}

function parseJsonCliError(stderr: string): { errorType?: string; error?: string } | null {
  const lines = stderr.split(/\r?\n/).map((l) => l.trim()).filter(Boolean);
  for (let i = lines.length - 1; i >= 0; i--) {
    const line = lines[i];
    if (!line.startsWith("{")) continue;
    try {
      const parsed = JSON.parse(line);
      if (parsed && typeof parsed === "object" && parsed.ok === false && typeof parsed.error === "string") {
        return {
          errorType: typeof parsed.error_type === "string" ? parsed.error_type : undefined,
          error: parsed.error,
        };
      }
    } catch {
      // continue
    }
  }
  return null;
}

export interface SuperoptCliOptions {
  subcommand: "validate-ir" | "propose-square" | "discover-rewrites" | "pmu-calibrate" | "trace-select";
  cliFlags?: string[];
  stdinPayload: unknown;
  superoptRoot?: string;
  pythonBin?: string;
  timeoutMs?: number;
  abort?: AbortSignal;
}

export async function runSuperoptCli(options: SuperoptCliOptions): Promise<Record<string, unknown>> {
  if (options.stdinPayload === undefined) {
    throw new Error(`Missing stdin payload for superopt ${options.subcommand}`);
  }
  if (options.abort?.aborted) {
    throw new Error(`superopt CLI aborted (${options.subcommand})`);
  }

  const root = resolveSuperoptRoot(options.superoptRoot);
  const pythonBin = resolveSuperoptPython(options.pythonBin, root);
  const timeoutMs = clampCliTimeout(options.timeoutMs);
  const inputText = typeof options.stdinPayload === "string"
    ? options.stdinPayload
    : JSON.stringify(options.stdinPayload);
  const argv = ["-m", "superopt", "--json-errors", options.subcommand, ...(options.cliFlags ?? []), "--input", "-"];

  const env: NodeJS.ProcessEnv = { ...process.env, PYTHONIOENCODING: "utf-8" };
  if (root !== null) {
    env.PYTHONPATH = env.PYTHONPATH ? `${root}${path.delimiter}${env.PYTHONPATH}` : root;
  } else {
    env.PYTHONSAFEPATH = "1";
  }

  return await new Promise<Record<string, unknown>>((resolve, reject) => {
    let stdout = "";
    let stderr = "";
    let totalBytes = 0;
    let settled = false;
    let failureReason = "";
    let timer: ReturnType<typeof setTimeout> | undefined;
    let killTimer: ReturnType<typeof setTimeout> | undefined;

    let child: ChildProcess;
    try {
      child = spawn(pythonBin, argv, {
        cwd: root ?? os.tmpdir(),
        env,
        detached: process.platform !== "win32",
        stdio: ["pipe", "pipe", "pipe"],
      });
    } catch (err) {
      const msg = err instanceof Error ? err.message : String(err);
      reject(new Error(`environment_unavailable: failed to launch superopt python (${pythonBin}): ${msg}`));
      return;
    }

    const killTree = (signal: NodeJS.Signals) => {
      try {
        if (process.platform !== "win32" && child.pid !== undefined) {
          process.kill(-child.pid, signal);
        } else if (process.platform === "win32" && child.pid !== undefined) {
          spawnSync("taskkill", ["/PID", String(child.pid), "/T", "/F"], { stdio: "ignore" });
        } else {
          child.kill(signal);
        }
      } catch {
        try {
          child.kill(signal);
        } catch {
          // already exited
        }
      }
    };

    const stopWithReason = (reason: string) => {
      if (failureReason) return;
      failureReason = reason;
      killTree("SIGTERM");
      killTimer = setTimeout(() => killTree("SIGKILL"), 250);
      killTimer.unref();
    };

    const onAbort = () => {
      if (!failureReason) failureReason = `superopt CLI aborted (${options.subcommand})`;
      killTree("SIGKILL");
    };

    const cleanup = () => {
      options.abort?.removeEventListener("abort", onAbort);
      if (timer) clearTimeout(timer);
      if (killTimer) clearTimeout(killTimer);
    };

    const finishResolve = (val: Record<string, unknown>) => {
      if (settled) return;
      settled = true;
      cleanup();
      resolve(val);
    };

    const finishReject = (err: Error) => {
      if (settled) return;
      settled = true;
      cleanup();
      reject(err);
    };

    options.abort?.addEventListener("abort", onAbort, { once: true });
    if (options.abort?.aborted) {
      onAbort();
    }

    timer = setTimeout(() => {
      stopWithReason(`superopt CLI timed out after ${timeoutMs}ms (${options.subcommand})`);
    }, timeoutMs);
    timer.unref();

    const onChunk = (target: "stdout" | "stderr", chunk: Buffer) => {
      totalBytes += chunk.length;
      if (totalBytes > MAX_SUPEROPT_CLI_OUTPUT_BYTES) {
        stopWithReason(`superopt CLI output exceeded ${MAX_SUPEROPT_CLI_OUTPUT_BYTES} bytes (${options.subcommand})`);
        return;
      }
      if (target === "stdout") stdout += chunk.toString("utf8");
      else stderr += chunk.toString("utf8");
    };

    child.stdout?.on("data", (chunk: Buffer) => onChunk("stdout", chunk));
    child.stderr?.on("data", (chunk: Buffer) => onChunk("stderr", chunk));
    child.stdin?.on("error", () => {
      // close event handles process error reporting
    });

    child.on("error", (err) => {
      const errno = (err as NodeJS.ErrnoException).code;
      if (errno === "ENOENT") {
        finishReject(new Error(`environment_unavailable: Python interpreter '${pythonBin}' not found for superopt CLI`));
      } else {
        finishReject(new Error(`superopt CLI spawn error (${options.subcommand}): ${err.message}`));
      }
    });

    child.on("close", (code, signal) => {
      if (failureReason) {
        finishReject(new Error(failureReason));
        return;
      }
      if (code !== 0 || signal) {
        const jsonErr = parseJsonCliError(stderr);
        if (jsonErr) {
          finishReject(
            new Error(
              `superopt ${options.subcommand} failed (${jsonErr.errorType ?? "Error"}): ${jsonErr.error}`,
            ),
          );
          return;
        }
        if (root === null && /No module named ['"]?superopt\b/i.test(stderr)) {
          finishReject(
            new Error(
              "environment_unavailable: lean-kernel-superopt not found (install lean-kernel-superopt or set LEAN_KERNEL_SUPEROPT_ROOT)",
            ),
          );
          return;
        }
        const status = signal ? `signal ${signal}` : `exit ${code}`;
        const detail = stderr.trim() || stdout.trim() || "unknown error";
        finishReject(new Error(`superopt ${options.subcommand} failed (${status}): ${detail}`));
        return;
      }

      const trimmed = stdout.trim();
      if (!trimmed) {
        finishReject(new Error(`superopt ${options.subcommand} returned empty stdout`));
        return;
      }
      try {
        const parsed = JSON.parse(trimmed);
        finishResolve(record(parsed));
      } catch (err) {
        const msg = err instanceof Error ? err.message : String(err);
        finishReject(new Error(`superopt ${options.subcommand} returned invalid JSON: ${msg}`));
      }
    });

    child.stdin?.end(inputText, "utf8");
  });
}

const DISCOVER_BACKENDS = new Set(["auto", "z3", "bnb", "cpsat", "egglog", "optisat"]);
const TRACE_BACKENDS = new Set(["auto", "z3", "bnb", "cpsat"]);

function optionalBoundedIntFlag(value: unknown, min: number, max: number, label: string, flag: string, out: string[]): void {
  if (value === undefined) return;
  if (typeof value !== "number" || !Number.isInteger(value) || value < min || value > max) {
    throw new Error(`Invalid ${label}: expected integer in [${min}, ${max}]`);
  }
  out.push(flag, String(value));
}

export async function runSuperoptValidateIr(args: {
  irBundle: unknown;
  superoptRoot?: string;
  pythonBin?: string;
  timeoutMs?: number;
  abort?: AbortSignal;
}): Promise<Record<string, unknown>> {
  if (args.irBundle === undefined || args.irBundle === null) {
    throw new Error("Missing required argument: 'irBundle'");
  }
  return await runSuperoptCli({
    subcommand: "validate-ir",
    stdinPayload: args.irBundle,
    superoptRoot: args.superoptRoot,
    pythonBin: args.pythonBin,
    timeoutMs: args.timeoutMs,
    abort: args.abort,
  });
}

export async function runSuperoptDiscoverRewrites(args: {
  irBundle: unknown;
  backend?: string;
  maxIterations?: number;
  maxNodes?: number;
  maxClasses?: number;
  portfolioLimit?: number;
  superoptRoot?: string;
  pythonBin?: string;
  timeoutMs?: number;
  abort?: AbortSignal;
}): Promise<Record<string, unknown>> {
  if (args.irBundle === undefined || args.irBundle === null) {
    throw new Error("Missing required argument: 'irBundle'");
  }
  const cliFlags: string[] = [];
  if (args.backend !== undefined) {
    if (!DISCOVER_BACKENDS.has(args.backend)) {
      throw new Error(`Unsupported discovery backend: ${args.backend}`);
    }
    cliFlags.push("--backend", args.backend);
  }
  optionalBoundedIntFlag(args.maxIterations, 0, 64, "maxIterations", "--max-iters", cliFlags);
  optionalBoundedIntFlag(args.maxNodes, 1, 4096, "maxNodes", "--max-nodes", cliFlags);
  optionalBoundedIntFlag(args.maxClasses, 1, 4096, "maxClasses", "--max-classes", cliFlags);
  optionalBoundedIntFlag(args.portfolioLimit, 1, 64, "portfolioLimit", "--portfolio-limit", cliFlags);
  return await runSuperoptCli({
    subcommand: "discover-rewrites",
    cliFlags,
    stdinPayload: args.irBundle,
    superoptRoot: args.superoptRoot,
    pythonBin: args.pythonBin,
    timeoutMs: args.timeoutMs,
    abort: args.abort,
  });
}

export async function runSuperoptPmuCalibrate(args: {
  pmuPayload: Record<string, unknown>;
  superoptRoot?: string;
  pythonBin?: string;
  timeoutMs?: number;
  abort?: AbortSignal;
}): Promise<Record<string, unknown>> {
  if (!args.pmuPayload || typeof args.pmuPayload !== "object" || Array.isArray(args.pmuPayload)) {
    throw new Error("Missing or invalid argument: 'pmuPayload' (expected JSON object)");
  }
  const payload = args.pmuPayload;
  const isReportEnvelope = payload.op === "benchlab_report" ||
    payload.schema === "bench-report-v1" || payload.schema === "bench-report-v2";
  const report = record(isReportEnvelope && Object.hasOwn(payload, "report") ? payload.report : payload);
  const isV2 = report?.schema === "bench-report-v2";
  const upgrade = "environment_unavailable: install a lean-kernel-superopt reader that supports bench-report-v2";
  let result: Record<string, unknown>;
  try {
    result = await runSuperoptCli({
      subcommand: "pmu-calibrate",
      stdinPayload: payload,
      superoptRoot: args.superoptRoot,
      pythonBin: args.pythonBin,
      timeoutMs: args.timeoutMs,
      abort: args.abort,
    });
  } catch (error) {
    if (isV2 && error instanceof Error &&
        /: (?:Expected a bench-report-v1 object|PMU calibration payload requires a non-empty string 'op')$/.test(error.message)) {
      throw new Error(upgrade, { cause: error });
    }
    throw error;
  }
  if (isV2 && (result.op !== "benchlab_report" || result.source_schema !== "bench-report-v2")) {
    throw new Error(upgrade);
  }
  const provenance = report?.provenance as Record<string, unknown> | undefined;
  if (isV2 && (typeof report.run_id !== "string" || result.run_id !== report.run_id ||
      typeof provenance?.mode !== "string" || result.mode !== provenance.mode ||
      result.promotion_eligible !== false ||
      !report.evidence || !isDeepStrictEqual(result.declared_evidence, report.evidence) ||
      Object.values(record(result.candidates)).some(candidate => {
        const output = record(candidate);
        return output.verdict === "PROMOTE" ||
          Object.values(record(output.slots)).some(slot => record(slot).verdict === "PROMOTE");
      }))) {
    throw new Error("superopt pmu-calibrate returned an inconsistent bench-report-v2 result");
  }
  return result;
}

export async function runSuperoptTraceSelect(args: {
  tracePayload: unknown;
  backend?: string;
  superoptRoot?: string;
  pythonBin?: string;
  timeoutMs?: number;
  abort?: AbortSignal;
}): Promise<Record<string, unknown>> {
  if (args.tracePayload === undefined || args.tracePayload === null) {
    throw new Error("Missing required argument: 'tracePayload'");
  }
  const cliFlags: string[] = [];
  if (args.backend !== undefined) {
    if (!TRACE_BACKENDS.has(args.backend)) {
      throw new Error(`Unsupported trace_select backend: ${args.backend}`);
    }
    cliFlags.push("--backend", args.backend);
  }
  return await runSuperoptCli({
    subcommand: "trace-select",
    cliFlags,
    stdinPayload: args.tracePayload,
    superoptRoot: args.superoptRoot,
    pythonBin: args.pythonBin,
    timeoutMs: args.timeoutMs,
    abort: args.abort,
  });
}
