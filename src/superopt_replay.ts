import { createHash } from "node:crypto";

export const SUPEROPT_REPLAY_SYMBOL = "superopt_square_replay";
export const SUPEROPT_REPLAY_LEAN_VERSION = "4.33.1";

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

function checkIREvidence(value: unknown, proposal: Record<string, unknown>, oldTerm: string) {
  const evidence = record(value);
  const bundleText = boundedText(evidence.bundleJson, "canonical IR bundle", 512 * 1024);
  const bundleSha256 = digest(bundleText);
  if (proposal.ir_bundle_sha256 !== bundleSha256) throw new Error("IR bundle digest mismatch");
  const bundle = record(JSON.parse(bundleText));
  if (bundle.schema_version !== "lean-analyzer.superopt-ir.v1" || bundle.root_role !== "decl-body"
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
