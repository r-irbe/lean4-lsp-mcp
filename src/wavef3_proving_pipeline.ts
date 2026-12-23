/**
 * wavef3_proving_pipeline.ts
 *
 * Wave F.3 integrations for lean4-lsp-mcp:
 *  1. Goedel-Architect (arXiv:2606.06468): DAG blueprint parser for `sorry_using [...]`
 *     placeholders, Kahn topological parallel wave scheduler, isolated lemma context
 *     slicer, and global refinement blast-radius feedback.
 *  2. Kimina Lean Server (arXiv:2504.21230) & Kimina-Prover (arXiv:2504.11354):
 *     Header/body splitter with SHA-256 header key, bounded-concurrency LRU worker pool
 *     reusing warmed import contexts across batch verification payloads, and Formal
 *     Reasoning Pattern (`have`/`suffices`) sketch extractor.
 *  3. LeanHammer (arXiv:2506.07477): LeanPremise-style local hypothesis relevance
 *     ranking and fail-closed tactic cascade (`hammer` -> `grind` / `aesop` / `omega` /
 *     `simp_all`) gated on available imports.
 *
 * Scoped Unicode policy (INV-001; typographic-free ASCII).
 */

import { createHash } from "node:crypto";
import { stripLeanCommentsAndStrings } from "./lean_source.ts";

// ============================================================================
// 1. Goedel-Architect Blueprint DAG & Parallel Proving Scheduler
// ============================================================================

export interface BlueprintDagNode {
  name: string;
  kind: "theorem" | "lemma" | "def";
  line: number;
  startOffset: number;
  endOffset: number;
  hasSorry: boolean;
  explicitDeps: string[];
  inferredDeps: string[];
  allDeps: string[];
}

export interface BlueprintDagSchedule {
  schemaVersion: 1;
  nodes: BlueprintDagNode[];
  waves: string[][];
  sinks: string[];
  unprovedNodes: string[];
  cycles: string[][];
  isAcyclic: boolean;
}

export interface GlobalRefinementFeedback {
  failedNodes: string[];
  blockedDownstream: string[];
  affectedSinks: string[];
  recommendation: string;
}

const DECL_HEADER_RE =
  /(?:^|\n)[ \t]*(?:@\[[^\n]*\][ \t]*\n?[ \t]*)*(?:(?:private|protected|public|noncomputable|scoped)[ \t]+)*(theorem|lemma|def)[ \t]+([A-Za-z_][A-Za-z0-9_.']*)/g;

/**
 * Parses a Lean 4 blueprint file containing `theorem`/`lemma`/`def` declarations and
 * Goedel-Architect `sorry_using [dep1, dep2, ...]` placeholders into a validated DAG
 * with parallel proving waves.
 */
export function parseBlueprintSorryUsingDag(source: string): BlueprintDagSchedule {
  const clean = stripLeanCommentsAndStrings(source);
  const matches = [...clean.matchAll(DECL_HEADER_RE)];

  const rawNodes: Array<{
    name: string;
    kind: "theorem" | "lemma" | "def";
    line: number;
    startOffset: number;
    endOffset: number;
    bodyClean: string;
  }> = [];

  for (let i = 0; i < matches.length; i++) {
    const m = matches[i];
    const startOffset = (m.index ?? 0) + (m[0].startsWith("\n") ? 1 : 0);
    const nextMatch = matches[i + 1];
    const endOffset = nextMatch
      ? (nextMatch.index ?? clean.length) + (nextMatch[0].startsWith("\n") ? 1 : 0)
      : clean.length;
    const line = clean.slice(0, startOffset).split("\n").length;
    rawNodes.push({
      name: m[2],
      kind: m[1] as "theorem" | "lemma" | "def",
      line,
      startOffset,
      endOffset,
      bodyClean: clean.slice(startOffset, endOffset),
    });
  }

  const knownNames = new Set(rawNodes.map((n) => n.name));
  const nodes: BlueprintDagNode[] = rawNodes.map((raw) => {
    const explicitSet = new Set<string>();
    const sorryUsingMatches = [...raw.bodyClean.matchAll(/\bsorry_using\s*\[([^\]]*)\]/g)];
    for (const sm of sorryUsingMatches) {
      for (const tok of sm[1].split(",")) {
        const dep = tok.trim();
        if (dep && dep !== raw.name && knownNames.has(dep)) {
          explicitSet.add(dep);
        }
      }
    }

    const hasSorry = /\bsorry_using\b|\bsorry\b|\badmit\b/.test(raw.bodyClean);

    // Infer intra-file dependencies by scanning identifier tokens in body after header name.
    const inferredSet = new Set<string>();
    const afterNameIdx = raw.bodyClean.indexOf(raw.name) + raw.name.length;
    const remainder = raw.bodyClean.slice(Math.max(0, afterNameIdx));
    const identRe = /\b([A-Za-z_][A-Za-z0-9_.']*)\b/g;
    for (const im of remainder.matchAll(identRe)) {
      const ident = im[1];
      if (ident !== raw.name && knownNames.has(ident) && !explicitSet.has(ident)) {
        inferredSet.add(ident);
      }
    }

    const explicitDeps = [...explicitSet].sort();
    const inferredDeps = [...inferredSet].sort();
    const allDeps = [...new Set([...explicitDeps, ...inferredDeps])].sort();

    return {
      name: raw.name,
      kind: raw.kind,
      line: raw.line,
      startOffset: raw.startOffset,
      endOffset: raw.endOffset,
      hasSorry,
      explicitDeps,
      inferredDeps,
      allDeps,
    };
  });

  // Build adjacency and in-degree maps for Kahn's topological wave schedule.
  const inDegree = new Map<string, number>();
  const dependents = new Map<string, string[]>();
  for (const n of nodes) {
    inDegree.set(n.name, n.allDeps.length);
    if (!dependents.has(n.name)) dependents.set(n.name, []);
    for (const dep of n.allDeps) {
      const list = dependents.get(dep) ?? [];
      list.push(n.name);
      dependents.set(dep, list);
    }
  }

  const waves: string[][] = [];
  const visited = new Set<string>();
  let frontier = nodes
    .filter((n) => (inDegree.get(n.name) ?? 0) === 0)
    .map((n) => n.name)
    .sort();

  while (frontier.length > 0) {
    waves.push(frontier);
    const nextFrontier: string[] = [];
    for (const cur of frontier) {
      visited.add(cur);
      for (const child of dependents.get(cur) ?? []) {
        const nextDeg = (inDegree.get(child) ?? 0) - 1;
        inDegree.set(child, nextDeg);
        if (nextDeg === 0) nextFrontier.push(child);
      }
    }
    frontier = nextFrontier.sort();
  }

  const remaining = nodes.filter((n) => !visited.has(n.name)).map((n) => n.name);
  const cycles: string[][] = remaining.length > 0 ? [remaining] : [];
  const sinks = nodes
    .filter((n) => (dependents.get(n.name)?.length ?? 0) === 0)
    .map((n) => n.name)
    .sort();
  const unprovedNodes = nodes.filter((n) => n.hasSorry).map((n) => n.name);

  return {
    schemaVersion: 1,
    nodes,
    waves,
    sinks,
    unprovedNodes,
    cycles,
    isAcyclic: cycles.length === 0,
  };
}

/**
 * Slices a blueprint Lean 4 file down to the header plus only the transitive upstream
 * dependencies of `targetNode` and `targetNode` itself, matching Goedel-Architect's
 * isolated parallel prover worker dispatch.
 */
export function sliceIsolatedLemmaContext(
  source: string,
  dag: BlueprintDagSchedule,
  targetNode: string
): string {
  const byName = new Map(dag.nodes.map((n) => [n.name, n]));
  const target = byName.get(targetNode);
  if (!target) {
    throw new Error(`Unknown blueprint DAG node: ${targetNode}`);
  }

  const needed = new Set<string>();
  const stack = [targetNode];
  while (stack.length > 0) {
    const cur = stack.pop()!;
    if (needed.has(cur)) continue;
    needed.add(cur);
    const node = byName.get(cur);
    if (node) {
      for (const dep of node.allDeps) stack.push(dep);
    }
  }

  const firstDeclStart = dag.nodes.length > 0 ? dag.nodes[0].startOffset : source.length;
  const header = source.slice(0, firstDeclStart).trimEnd();
  const orderedChunks = dag.nodes
    .filter((n) => needed.has(n.name))
    .map((n) => source.slice(n.startOffset, n.endOffset).trim());

  return [header, ...orderedChunks].filter(Boolean).join("\n\n") + "\n";
}

/**
 * Computes Goedel-Architect global refinement feedback when one or more DAG nodes fail
 * to prove, identifying the downstream blast radius and affected sink theorems.
 */
export function buildGlobalRefinementFeedback(
  dag: BlueprintDagSchedule,
  failedNodes: string[]
): GlobalRefinementFeedback {
  const dependents = new Map<string, string[]>();
  for (const n of dag.nodes) {
    for (const dep of n.allDeps) {
      const list = dependents.get(dep) ?? [];
      list.push(n.name);
      dependents.set(dep, list);
    }
  }

  const failedSet = new Set(failedNodes);
  const blocked = new Set<string>();
  const queue = [...failedNodes];
  while (queue.length > 0) {
    const cur = queue.shift()!;
    for (const child of dependents.get(cur) ?? []) {
      if (!failedSet.has(child) && !blocked.has(child)) {
        blocked.add(child);
        queue.push(child);
      }
    }
  }

  const sinkSet = new Set(dag.sinks);
  const affectedSinks = [...new Set([...failedNodes, ...blocked])]
    .filter((n) => sinkSet.has(n))
    .sort();
  const blockedDownstream = [...blocked].sort();

  const recommendation =
    failedNodes.length === 0
      ? "All scheduled DAG nodes closed; ready for full-file kernel verification."
      : `Global refinement required: ${failedNodes.length} node(s) failed (${failedNodes.join(", ")}), blocking ${blockedDownstream.length} downstream node(s) and ${affectedSinks.length} sink(s). Strengthen or split the failed lemma statements in the blueprint rather than retrying identical local tactic scripts.`;

  return {
    failedNodes: [...failedNodes].sort(),
    blockedDownstream,
    affectedSinks,
    recommendation,
  };
}

// ============================================================================
// 2. Kimina Lean Server Batch Worker Pool & Formal Reasoning Pattern
// ============================================================================

export interface LeanHeaderBodySplit {
  header: string;
  body: string;
  headerHash: string;
}

/**
 * Splits a Lean 4 verification snippet into its canonical import/option header H
 * and declaration/proof body B, producing a deterministic SHA-256 header key for
 * Kimina-style LRU worker reuse.
 */
export function splitLeanHeaderAndBody(snippet: string): LeanHeaderBodySplit {
  const lines = snippet.replace(/\r\n/g, "\n").split("\n");
  const headerLines: string[] = [];
  let bodyStart = 0;

  for (let i = 0; i < lines.length; i++) {
    const trimmed = lines[i].trim();
    if (
      trimmed === "" ||
      trimmed.startsWith("--") ||
      /^import\s+/.test(trimmed) ||
      /^set_option\s+/.test(trimmed) ||
      /^open\s+/.test(trimmed) ||
      /^universe\s+/.test(trimmed)
    ) {
      headerLines.push(lines[i]);
      bodyStart = i + 1;
    } else {
      break;
    }
  }

  const header = headerLines.join("\n").trim();
  const body = lines.slice(bodyStart).join("\n").trim();
  const normalizedHeader = header
    .split("\n")
    .map((l) => l.trim())
    .filter((l) => l.length > 0 && !l.startsWith("--"))
    .join("\n");
  const headerHash = createHash("sha256").update(normalizedHeader).digest("hex").slice(0, 16);
  return { header, body, headerHash };
}

export interface BatchVerificationItem {
  customId: string;
  code: string;
  timeoutMs?: number;
}

export interface BatchVerificationResult {
  customId: string;
  ok: boolean;
  headerHash: string;
  cacheHit: boolean;
  workerId: number;
  elapsedMs: number;
  diagnostics: string[];
}

export interface BatchVerificationReport {
  schemaVersion: 1;
  results: BatchVerificationResult[];
  metrics: {
    totalVerified: number;
    passed: number;
    failed: number;
    cacheHits: number;
    cacheMisses: number;
    evictions: number;
    maxConcurrencyUsed: number;
  };
}

export type LeanWorkerVerifyFn = (input: {
  workerId: number;
  header: string;
  body: string;
  headerHash: string;
  warm: boolean;
  timeoutMs: number;
}) => Promise<{ ok: boolean; diagnostics?: string[] }>;

interface WorkerSlot {
  id: number;
  busy: boolean;
  headerHash: string | null;
  lastUsedSeq: number;
}

/**
 * Kimina Lean Server (arXiv:2504.21230) style bounded worker pool with header-keyed
 * LRU routing: prefers idle workers whose warmed import header matches `headerHash`,
 * otherwise allocates an empty slot or evicts the least-recently-used idle worker.
 */
export interface KiminaBatchWorkerPoolOptions {
  /** Optional host-resource admission hook invoked before starting each batch item. */
  admitSlot?: () => Promise<(() => void) | void> | (() => void) | void;
}

export class KiminaBatchWorkerPool {
  private readonly slots: WorkerSlot[];
  private readonly defaultTimeoutMs: number;
  private readonly admitSlot?: KiminaBatchWorkerPoolOptions["admitSlot"];
  private seq = 0;

  constructor(maxWorkers = 4, defaultTimeoutMs = 30_000, options: KiminaBatchWorkerPoolOptions = {}) {
    const count = Math.max(1, Math.floor(maxWorkers));
    this.defaultTimeoutMs = Math.max(100, defaultTimeoutMs);
    this.admitSlot = options.admitSlot;
    this.slots = Array.from({ length: count }, (_, id) => ({
      id,
      busy: false,
      headerHash: null,
      lastUsedSeq: 0,
    }));
  }

  private acquireSlot(headerHash: string): { slot: WorkerSlot; cacheHit: boolean; evicted: boolean } | null {
    const idle = this.slots.filter((s) => !s.busy);
    if (idle.length === 0) return null;

    // 1. Prefer an idle worker already warmed with the exact headerHash.
    const warmMatch = idle.find((s) => s.headerHash === headerHash);
    if (warmMatch) {
      warmMatch.busy = true;
      warmMatch.lastUsedSeq = ++this.seq;
      return { slot: warmMatch, cacheHit: true, evicted: false };
    }

    // 2. Otherwise prefer a cold (uninitialized) worker slot.
    const cold = idle.find((s) => s.headerHash === null);
    if (cold) {
      cold.busy = true;
      cold.headerHash = headerHash;
      cold.lastUsedSeq = ++this.seq;
      return { slot: cold, cacheHit: false, evicted: false };
    }

    // 3. Otherwise evict the least-recently-used idle worker.
    idle.sort((a, b) => a.lastUsedSeq - b.lastUsedSeq);
    const victim = idle[0];
    victim.busy = true;
    victim.headerHash = headerHash;
    victim.lastUsedSeq = ++this.seq;
    return { slot: victim, cacheHit: false, evicted: true };
  }

  async verifyBatch(
    items: BatchVerificationItem[],
    verifier: LeanWorkerVerifyFn
  ): Promise<BatchVerificationReport> {
    const results: BatchVerificationResult[] = new Array(items.length);
    let cacheHits = 0;
    let cacheMisses = 0;
    let evictions = 0;
    let activeConcurrency = 0;
    let maxConcurrencyUsed = 0;

    // Group-friendly queue: process items in arrival order, waking waiters as slots free.
    let nextIdx = 0;
    const waiters: Array<() => void> = [];

    const waitForSlot = () =>
      new Promise<void>((resolve) => {
        waiters.push(resolve);
      });

    const notifyWaiter = () => {
      const next = waiters.shift();
      if (next) next();
    };

    const runOne = async (idx: number): Promise<void> => {
      const item = items[idx];
      const split = splitLeanHeaderAndBody(item.code);
      let lease = this.acquireSlot(split.headerHash);
      while (!lease) {
        await waitForSlot();
        lease = this.acquireSlot(split.headerHash);
      }

      if (lease.cacheHit) cacheHits++;
      else cacheMisses++;
      if (lease.evicted) evictions++;

      activeConcurrency++;
      if (activeConcurrency > maxConcurrencyUsed) {
        maxConcurrencyUsed = activeConcurrency;
      }

      const t0 = Date.now();
      let releaseAdmission: (() => void) | undefined;
      try {
        if (this.admitSlot) {
          const maybeRelease = await this.admitSlot();
          if (typeof maybeRelease === "function") releaseAdmission = maybeRelease;
        }
        const res = await verifier({
          workerId: lease.slot.id,
          header: split.header,
          body: split.body,
          headerHash: split.headerHash,
          warm: lease.cacheHit,
          timeoutMs: item.timeoutMs ?? this.defaultTimeoutMs,
        });
        results[idx] = {
          customId: item.customId,
          ok: Boolean(res.ok),
          headerHash: split.headerHash,
          cacheHit: lease.cacheHit,
          workerId: lease.slot.id,
          elapsedMs: Date.now() - t0,
          diagnostics: res.diagnostics ?? [],
        };
      } catch (err) {
        results[idx] = {
          customId: item.customId,
          ok: false,
          headerHash: split.headerHash,
          cacheHit: lease.cacheHit,
          workerId: lease.slot.id,
          elapsedMs: Date.now() - t0,
          diagnostics: [err instanceof Error ? err.message : String(err)],
        };
      } finally {
        releaseAdmission?.();
        activeConcurrency--;
        lease.slot.busy = false;
        notifyWaiter();
      }
    };

    const tasks: Array<Promise<void>> = [];
    while (nextIdx < items.length) {
      tasks.push(runOne(nextIdx++));
    }
    await Promise.all(tasks);

    const passed = results.filter((r) => r.ok).length;
    return {
      schemaVersion: 1,
      results,
      metrics: {
        totalVerified: results.length,
        passed,
        failed: results.length - passed,
        cacheHits,
        cacheMisses,
        evictions,
        maxConcurrencyUsed,
      },
    };
  }
}

export interface FormalReasoningSketch {
  stepCount: number;
  steps: Array<{ kind: "have" | "suffices"; name: string; statement: string }>;
  isStructured: boolean;
}

/**
 * Extracts Kimina-Prover (arXiv:2504.11354) Formal Reasoning Pattern intermediate
 * `have` / `suffices` steps from a Lean 4 proof body.
 */
export function extractFormalReasoningSketch(leanProof: string): FormalReasoningSketch {
  const clean = stripLeanCommentsAndStrings(leanProof);
  const steps: Array<{ kind: "have" | "suffices"; name: string; statement: string }> = [];
  const stepRe = /(?:^|\n)[ \t]*(have|suffices)[ \t]+([A-Za-z_][A-Za-z0-9_']*)?[ \t]*:[ \t]*([^\n:=]+)/g;
  for (const m of clean.matchAll(stepRe)) {
    steps.push({
      kind: m[1] as "have" | "suffices",
      name: (m[2] ?? "_").trim(),
      statement: m[3].trim(),
    });
  }
  return {
    stepCount: steps.length,
    steps,
    isStructured: steps.length > 0,
  };
}

// ============================================================================
// 3. LeanHammer Premise-Aware Tactic Cascade Dispatcher
// ============================================================================

export interface HammerDispatchInput {
  goalType: string;
  localHyps: string[];
  imports?: string[];
  hasHammerImport?: boolean;
  hasAesopImport?: boolean;
  hasDuperImport?: boolean;
  maxPremises?: number;
}

export interface HammerDispatchStep {
  rank: number;
  tactic: string;
  engine: "LeanHammer" | "LeanCore" | "Aesop" | "Duper";
  rationale: string;
}

export interface HammerDispatchPlan {
  schemaVersion: 1;
  rankedLocalPremises: string[];
  hammerAvailable: boolean;
  steps: HammerDispatchStep[];
}

function tokenizeMathIdentifiers(text: string): Set<string> {
  const stop = new Set(["forall", "exists", "Prop", "Type", "Sort", "fun", "let", "in", "by", "true", "false"]);
  const out = new Set<string>();
  for (const m of text.matchAll(/\b([A-Za-z_][A-Za-z0-9_.']*)\b/g)) {
    if (!stop.has(m[1])) out.add(m[1]);
  }
  return out;
}

/**
 * Builds a LeanHammer (arXiv:2506.07477) premise-aware tactic cascade:
 *  - Scores local context hypotheses (`h : T`) by symbol overlap with `goalType`
 *    (lightweight LeanPremise local-context adaptation).
 *  - Emits `hammer [...]` only when `Hammer` is imported; otherwise fails closed
 *    to core/Mathlib/Aesop/Duper tactics so core-only projects never emit invalid tactics.
 */
export function buildHammerDispatchPlan(input: HammerDispatchInput): HammerDispatchPlan {
  const imports = input.imports ?? [];
  const hammerAvailable =
    input.hasHammerImport ?? imports.some((imp) => /\bHammer\b/.test(imp));
  const aesopAvailable =
    input.hasAesopImport ?? (hammerAvailable || imports.some((imp) => /\bAesop\b|\bMathlib\b/.test(imp)));
  const duperAvailable =
    input.hasDuperImport ?? (hammerAvailable || imports.some((imp) => /\bDuper\b/.test(imp)));

  const goalTokens = tokenizeMathIdentifiers(input.goalType);
  const scoredHyps = input.localHyps
    .map((hyp) => {
      const colonIdx = hyp.indexOf(":");
      const name = colonIdx > 0 ? hyp.slice(0, colonIdx).trim() : hyp.trim();
      const typeStr = colonIdx > 0 ? hyp.slice(colonIdx + 1) : hyp;
      const hypTokens = tokenizeMathIdentifiers(typeStr);
      let overlap = 0;
      for (const t of hypTokens) {
        if (goalTokens.has(t)) overlap++;
      }
      return { name, overlap };
    })
    .filter((h) => h.name.length > 0)
    .sort((a, b) => b.overlap - a.overlap || a.name.localeCompare(b.name));

  const maxPremises = Math.max(1, input.maxPremises ?? 6);
  const rankedLocalPremises = scoredHyps
    .filter((h) => h.overlap > 0)
    .slice(0, maxPremises)
    .map((h) => h.name);

  const steps: HammerDispatchStep[] = [];
  const premiseList = rankedLocalPremises.join(", ");

  // Fast deterministic core closers first.
  if (/[0-9]|Nat|Int|\+|\-|<=|>=|<|>/.test(input.goalType)) {
    steps.push({
      rank: steps.length + 1,
      tactic: "omega",
      engine: "LeanCore",
      rationale: "Linear arithmetic/Nat/Int goal detected; try kernel-fast Presburger decision procedure first.",
    });
  }

  steps.push({
    rank: steps.length + 1,
    tactic: premiseList ? `grind [${premiseList}]` : "grind",
    engine: "LeanCore",
    rationale: "Congruence closure + E-matching seeded with top local premises.",
  });

  if (hammerAvailable) {
    steps.push({
      rank: steps.length + 1,
      tactic: premiseList ? `hammer [${premiseList}]` : "hammer",
      engine: "LeanHammer",
      rationale: "LeanHammer pipeline (LeanPremise + Aesop/Lean-auto -> ATP -> Duper proof reconstruction).",
    });
  }

  if (aesopAvailable) {
    steps.push({
      rank: steps.length + 1,
      tactic: "aesop",
      engine: "Aesop",
      rationale: "Best-first white-box rule search over local context and @[aesop] rules.",
    });
  }

  if (duperAvailable) {
    steps.push({
      rank: steps.length + 1,
      tactic: premiseList ? `duper [${premiseList}]` : "duper",
      engine: "Duper",
      rationale: "Superposition prover reconstruction directly inside Lean 4.",
    });
  }

  steps.push({
    rank: steps.length + 1,
    tactic: premiseList ? `simp_all [${premiseList}]` : "simp_all",
    engine: "LeanCore",
    rationale: "Contextual equational simplification fallback.",
  });

  return {
    schemaVersion: 1,
    rankedLocalPremises,
    hammerAvailable,
    steps,
  };
}
