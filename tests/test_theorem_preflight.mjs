import assert from "node:assert/strict";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { buildTheoremPreflightStatic } from "../src/sota_engines.ts";

const selectNone = [
  "theorem select_none (s : ProcessState) (u j : Nat) :",
  "    select s u j = none \u2194 \u2200 e \u2208 s.collected, \u00acqualifies s u j e :=",
  "  List.find?_eq_none",
].join("\n");

function preflight(t, source, name, siblings = {}) {
  const root = mkdtempSync(join(tmpdir(), "lean-preflight-test-"));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  const file = join(root, "Target.lean");
  writeFileSync(file, source);
  for (const [sibling, content] of Object.entries(siblings)) writeFileSync(join(root, sibling), content);
  return JSON.parse(buildTheoremPreflightStatic(root, file, name, "skipped"));
}

test("preflight excludes succeeding declarations from the symbolic select_none advice", (t) => {
  const report = preflight(t, [
    "namespace Trust2027CommandAware",
    selectNone,
    "def intervening := True",
    "theorem next_lemma : true = true := by decide",
    "end Trust2027CommandAware",
  ].join("\n"), "select_none");
  assert(!report.altProofAdvisor.recommendations.some(({ tactic }) => tactic === "decide"),
    "a following closed Bool equality cannot justify decide on select_none");
  assert(!report.similarProofs.some(({ theoremName }) => theoremName === "next_lemma"),
    "a following declaration must stay out of the similar-proof query");
});

test("preflight ignores nearer comments, strings and longer names and finds qualified declarations", (t) => {
  const report = preflight(t, [
    "namespace Trust2027CommandAware",
    "/- Outer comment /- nested -/",
    "theorem select_none : true = true := by decide",
    "-/",
    'def fake := "theorem select_none : true = true := by decide"',
    "-- theorem select_none : true = true := by decide",
    "theorem select_none_suffix : true = true := by decide",
    selectNone,
    "end Trust2027CommandAware",
  ].join("\n"), "Trust2027CommandAware.select_none", {
    "Sibling.lean": "theorem similar_term : True := by exact List.find?_eq_none\n",
  });
  assert.equal(report.altProofAdvisor.status, "available");
  assert(!report.altProofAdvisor.recommendations.some(({ tactic }) => tactic === "decide"));
  assert(report.similarProofs.some(({ theoremName }) => theoremName === "similar_term"),
    "the raw target term should remain in the retrieval query");
});

test("preflight keeps decide for a closed decidable goal", (t) => {
  const report = preflight(t, "theorem closed_bool : Bool.not false = true := by decide\n", "closed_bool");
  assert.equal(report.altProofAdvisor.bestTactic, "decide");
});

test("preflight respects Lean command boundaries across declaration indentation", (t) => {
  const source = [
    "theorem left_proof :",
    "True :=",
    "True.intro",
    "  theorem indented_peer : true = true := by decide",
  ].join("\n");
  const report = preflight(t, source, "left_proof");
  assert.equal(report.altProofAdvisor.status, "available");
  assert(!report.altProofAdvisor.recommendations.some(({ tactic }) => tactic === "decide"));
  assert(!report.similarProofs.some(({ theoremName }) => theoremName === "indented_peer"));
});

test("preflight exposes ambiguous and absent declarations without borrowing other proof advice", (t) => {
  const source = [
    "namespace A",
    "theorem duplicate : true = true := by decide",
    "end A",
    "namespace B",
    "theorem duplicate : false = false := by decide",
    "end B",
  ].join("\n");
  const ambiguous = preflight(t, source, "duplicate");
  const missing = preflight(t, source, "B.absent");
  assert.equal(ambiguous.altProofAdvisor.status, "ambiguous");
  assert.equal(missing.altProofAdvisor.status, "missing");
  assert.equal(ambiguous.altProofAdvisor.bestTactic, null);
  assert.equal(missing.altProofAdvisor.bestTactic, null);
  assert.equal(preflight(t, source, "B.duplicate").altProofAdvisor.bestTactic, "decide");
});
