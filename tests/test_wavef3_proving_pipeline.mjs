import test from "node:test";
import assert from "node:assert/strict";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import {
  parseBlueprintSorryUsingDag,
  sliceIsolatedLemmaContext,
  buildGlobalRefinementFeedback,
  splitLeanHeaderAndBody,
  KiminaBatchWorkerPool,
  extractFormalReasoningSketch,
  buildHammerDispatchPlan,
} from "../src/wavef3_proving_pipeline.ts";

const DIAMOND_BLUEPRINT = `import Mathlib.Data.Nat.Basic

set_option autoImplicit false

def scale (n : Nat) : Nat := n * 100

lemma helper_left (n : Nat) : scale n >= 0 := by
  sorry_using [scale]

lemma helper_right (n : Nat) : scale n + 1 > 0 := by
  sorry_using [scale]

theorem main_sink (n : Nat) : scale n + 1 > 0 := by
  sorry_using [helper_left, helper_right]
`;

test("Goedel-Architect DAG parser builds parallel waves and isolates lemma context", () => {
  const dag = parseBlueprintSorryUsingDag(DIAMOND_BLUEPRINT);
  assert.equal(dag.isAcyclic, true);
  assert.deepEqual(dag.sinks, ["main_sink"]);
  assert.deepEqual(dag.unprovedNodes, ["helper_left", "helper_right", "main_sink"]);
  assert.deepEqual(dag.waves, [
    ["scale"],
    ["helper_left", "helper_right"],
    ["main_sink"],
  ]);

  const slicedLeft = sliceIsolatedLemmaContext(DIAMOND_BLUEPRINT, dag, "helper_left");
  assert.match(slicedLeft, /def scale/);
  assert.match(slicedLeft, /lemma helper_left/);
  assert.doesNotMatch(slicedLeft, /lemma helper_right/);
  assert.doesNotMatch(slicedLeft, /theorem main_sink/);

  const fb = buildGlobalRefinementFeedback(dag, ["helper_left"]);
  assert.deepEqual(fb.blockedDownstream, ["main_sink"]);
  assert.deepEqual(fb.affectedSinks, ["main_sink"]);
  assert.match(fb.recommendation, /Global refinement required/);
});

test("Goedel-Architect DAG parser detects cycles cleanly", () => {
  const cyclic = `
lemma a : True := by sorry_using [b]
lemma b : True := by sorry_using [a]
`;
  const dag = parseBlueprintSorryUsingDag(cyclic);
  assert.equal(dag.isAcyclic, false);
  assert.equal(dag.cycles.length, 1);
  assert.deepEqual(dag.cycles[0].sort(), ["a", "b"]);
});

test("KiminaBatchWorkerPool reuses warmed headers via LRU and enforces maxConcurrency", async () => {
  const hdrA = "import Mathlib.Data.Nat.Basic\nset_option autoImplicit false";
  const hdrB = "import Mathlib.Data.Int.Basic\nset_option autoImplicit false";
  const hdrC = "import Mathlib.Data.Rat.Basic\nset_option autoImplicit false";

  const split1 = splitLeanHeaderAndBody(`${hdrA}\ntheorem t1 : 1 = 1 := rfl`);
  const split2 = splitLeanHeaderAndBody(`${hdrA}\n-- comment\ntheorem t2 : 2 = 2 := rfl`);
  assert.equal(split1.headerHash, split2.headerHash);
  assert.equal(split1.body, "theorem t1 : 1 = 1 := rfl");

  const pool = new KiminaBatchWorkerPool(2, 5000);
  const items = [
    { customId: "a1", code: `${hdrA}\ntheorem a1 : True := trivial` },
    { customId: "b1", code: `${hdrB}\ntheorem b1 : True := trivial` },
    { customId: "a2", code: `${hdrA}\ntheorem a2 : True := trivial` },
    { customId: "c1", code: `${hdrC}\ntheorem c1 : False := by sorry` },
  ];

  // Run sequentially in two batches to deterministically exercise warm hit + LRU eviction.
  const first = await pool.verifyBatch(items.slice(0, 2), async ({ body }) => {
    await new Promise((r) => setTimeout(r, 15));
    return { ok: !body.includes("sorry") };
  });
  assert.equal(first.metrics.maxConcurrencyUsed, 2);
  assert.equal(first.metrics.cacheHits, 0);
  assert.equal(first.metrics.cacheMisses, 2);

  const second = await pool.verifyBatch(items.slice(2), async ({ body }) => {
    await new Promise((r) => setTimeout(r, 10));
    return { ok: !body.includes("sorry") };
  });
  assert.equal(second.metrics.cacheHits, 1);
  assert.equal(second.metrics.evictions, 1);
  assert.equal(second.metrics.passed, 1);
  assert.equal(second.metrics.failed, 1);
});

test("Kimina-Prover Formal Reasoning Pattern extractor detects have/suffices steps", () => {
  const structured = `by
  have h1 : x + 0 = x := by simp
  suffices h2 : x <= x + 1 by omega
  omega`;
  const sketch = extractFormalReasoningSketch(structured);
  assert.equal(sketch.isStructured, true);
  assert.equal(sketch.stepCount, 2);
  assert.equal(sketch.steps[0].kind, "have");
  assert.equal(sketch.steps[0].name, "h1");
  assert.equal(sketch.steps[1].kind, "suffices");
  assert.equal(sketch.steps[1].name, "h2");

  const flat = extractFormalReasoningSketch("by simp; omega");
  assert.equal(flat.isStructured, false);
  assert.equal(flat.stepCount, 0);
});

test("LeanHammer dispatch ranks local premises and fails closed when Hammer is absent", () => {
  const corePlan = buildHammerDispatchPlan({
    goalType: "foo x + bar y <= baz z",
    localHyps: [
      "h_irrelevant : p = q",
      "h_foo : foo x <= 10",
      "h_bar_baz : bar y + 10 <= baz z",
    ],
    imports: ["Init"],
  });
  assert.equal(corePlan.hammerAvailable, false);
  assert.deepEqual(corePlan.rankedLocalPremises, ["h_bar_baz", "h_foo"]);
  assert.equal(corePlan.steps.some((s) => s.engine === "LeanHammer"), false);
  assert.equal(corePlan.steps[0].tactic, "omega");

  const hammerPlan = buildHammerDispatchPlan({
    goalType: "IsContinuous f",
    localHyps: ["hf : IsContinuous f"],
    imports: ["Hammer", "Mathlib.Topology.Basic"],
  });
  assert.equal(hammerPlan.hammerAvailable, true);
  assert.equal(hammerPlan.steps.some((s) => s.tactic === "hammer [hf]"), true);
});
