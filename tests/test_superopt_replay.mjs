// tests/test_superopt_replay.mjs
// Unit and MCP integration tests for compact square superoptimizer replay (`src/superopt_replay.ts`).
// Scoped Unicode policy (INV-001; typographic-free by default).

import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { test } from "node:test";
import { McpServer, TOOL_DEFINITIONS } from "../src/index.ts";
import {
  SUPEROPT_REPLAY_LEAN_VERSION,
  SUPEROPT_REPLAY_SYMBOL,
  prepareSuperoptReplay,
} from "../src/superopt_replay.ts";

const sha256 = (text) => createHash("sha256").update(text).digest("hex");

function makeSquareProposal(base, direction = "pow_to_mul") {
  const forward = direction === "pow_to_mul";
  const step = forward ? "L||\u2192#0" : "R||\u2192#0";
  const power = `(Nat.pow ${base} 2)`;
  const product = `(Nat.mul ${base} ${base})`;
  const oldTerm = forward ? power : product;
  const newTerm = forward ? product : power;
  const proof = forward ? `Nat.pow_two ${base}` : `(Nat.pow_two ${base}).symm`;
  const candidate_lean_source =
    `import Init\n\ndef candidate : Nat := ${newTerm}\n` +
    `theorem candidate_replay : ${oldTerm} = candidate := ${proof}\n`;
  return {
    schema_version: "lean-kernel-superopt.proposal.v1",
    entry_decl: "Demo.sq",
    rewrite_trace: {
      format: "compact-v1",
      steps: [step],
      digest: sha256(`compact-v1\n${step}`),
    },
    candidate_lean_source,
  };
}

function makeIREvidenceFixtures() {
  // Represents: (Nat.pow (Nat.add 3 0) 2)
  // Export uses natVal ("3"), Nat.zero, and OfNat.ofNat Nat 2 (instOfNatNat 2)
  const proposal = makeSquareProposal("(Nat.add 3 0)", "pow_to_mul");
  const subdag_nodes = [
    { id: 1, kind: "const", children: [], const_name: "Nat.pow" },
    { id: 2, kind: "const", children: [], const_name: "Nat.add" },
    { id: 3, kind: "natVal", children: [], nat_val: "3" },
    { id: 4, kind: "const", children: [], const_name: "Nat.zero" },
    { id: 5, kind: "app", children: [2, 3] },
    { id: 6, kind: "app", children: [5, 4] },
    { id: 7, kind: "app", children: [1, 6] },
    { id: 8, kind: "const", children: [], const_name: "OfNat.ofNat" },
    { id: 9, kind: "const", children: [], const_name: "Nat" },
    { id: 10, kind: "natVal", children: [], nat_val: "2" },
    { id: 11, kind: "const", children: [], const_name: "instOfNatNat" },
    { id: 12, kind: "app", children: [11, 10] },
    { id: 13, kind: "app", children: [8, 9] },
    { id: 14, kind: "app", children: [13, 10] },
    { id: 15, kind: "app", children: [14, 12] },
    { id: 16, kind: "app", children: [7, 15] },
  ];

  const exportLines = [
    JSON.stringify({
      meta: {
        lean: { version: SUPEROPT_REPLAY_LEAN_VERSION },
        exporter: { version: "3.1.0" },
        format: { version: "3.1.0" },
      },
    }),
    JSON.stringify({ in: 1, str: { pre: 0, str: "Demo" } }),
    JSON.stringify({ in: 2, str: { pre: 1, str: "sq" } }),
    JSON.stringify({ in: 3, str: { pre: 0, str: "Nat" } }),
    JSON.stringify({ in: 4, str: { pre: 3, str: "pow" } }),
    JSON.stringify({ in: 5, str: { pre: 3, str: "add" } }),
    JSON.stringify({ in: 6, str: { pre: 3, str: "zero" } }),
    JSON.stringify({ in: 7, str: { pre: 0, str: "OfNat" } }),
    JSON.stringify({ in: 8, str: { pre: 7, str: "ofNat" } }),
    JSON.stringify({ in: 9, str: { pre: 0, str: "instOfNatNat" } }),
    JSON.stringify({ ie: 1, const: { name: 4 } }),
    JSON.stringify({ ie: 2, const: { name: 5 } }),
    JSON.stringify({ ie: 3, natVal: "3" }),
    JSON.stringify({ ie: 4, const: { name: 6 } }),
    JSON.stringify({ ie: 5, app: { fn: 2, arg: 3 } }),
    JSON.stringify({ ie: 6, app: { fn: 5, arg: 4 } }),
    JSON.stringify({ ie: 7, app: { fn: 1, arg: 6 } }),
    JSON.stringify({ ie: 8, const: { name: 8 } }),
    JSON.stringify({ ie: 9, const: { name: 3 } }),
    JSON.stringify({ ie: 10, natVal: "2" }),
    JSON.stringify({ ie: 11, const: { name: 9 } }),
    JSON.stringify({ ie: 12, app: { fn: 11, arg: 10 } }),
    JSON.stringify({ ie: 13, app: { fn: 8, arg: 9 } }),
    JSON.stringify({ ie: 14, app: { fn: 13, arg: 10 } }),
    JSON.stringify({ ie: 15, app: { fn: 14, arg: 12 } }),
    JSON.stringify({ ie: 16, app: { fn: 7, arg: 15 } }),
    JSON.stringify({ def: { name: 2, value: 16 } }),
  ];
  const exportNdjson = exportLines.join("\n") + "\n";
  const source = "def Demo.sq : Nat := (3 + 0) ^ 2\n";
  const config = "[rules]\nno_grind = true\n";
  const bundleObj = {
    schema_version: "lean-analyzer.superopt-ir.v1",
    root_role: "decl-body",
    unresolved_bvar_count: 0,
    entry_decl: "Demo.sq",
    root_expr_id: 16,
    subdag_nodes,
    provenance: {
      source_sha256: sha256(source),
      export_sha256: sha256(exportNdjson),
      config_sha256: sha256(config),
      exporter_version: "3.1.0",
      lean_version: SUPEROPT_REPLAY_LEAN_VERSION,
    },
  };
  const bundleJson = JSON.stringify(bundleObj);
  proposal.ir_bundle_sha256 = sha256(bundleJson);
  return {
    proposal,
    irEvidence: { bundleJson, source, config, exportNdjson },
    bundleObj,
    exportLines,
  };
}

test("prepareSuperoptReplay accepts pow_to_mul, mul_to_pow, and nested Nat expressions", () => {
  const fwd = prepareSuperoptReplay(makeSquareProposal("3", "pow_to_mul"));
  assert.equal(fwd.direction, "pow_to_mul");
  assert.match(fwd.leanSource, /theorem superopt_square_replay : \(Nat\.pow 3 2\) = \(Nat\.mul 3 3\) := by/);
  assert.match(fwd.leanSource, /compact_replay "L\|\|\u2192#0" \[Nat\.pow_two\]/);
  assert.match(fwd.leanSource, /#print axioms superopt_square_replay/);

  const rev = prepareSuperoptReplay(makeSquareProposal("3", "mul_to_pow"));
  assert.equal(rev.direction, "mul_to_pow");
  assert.match(rev.leanSource, /theorem superopt_square_replay : \(Nat\.mul 3 3\) = \(Nat\.pow 3 2\) := by/);
  assert.match(rev.leanSource, /compact_replay "R\|\|\u2192#0" \[Nat\.pow_two\]/);

  const nested = prepareSuperoptReplay(makeSquareProposal("(Nat.add (Nat.succ 1) 2)", "pow_to_mul"));
  assert.equal(nested.direction, "pow_to_mul");
  assert.match(nested.leanSource, /\(Nat\.pow \(Nat\.add \(Nat\.succ 1\) 2\) 2\)/);
});

test("prepareSuperoptReplay verifies IR evidence (natVal, Nat.zero, OfNat.ofNat) and raw export provenance", () => {
  const { proposal, irEvidence } = makeIREvidenceFixtures();
  const res = prepareSuperoptReplay(proposal, irEvidence);
  assert.equal(res.direction, "pow_to_mul");
  assert.ok(res.ir);
  assert.equal(res.ir.bundleSha256, proposal.ir_bundle_sha256);
  assert.equal(res.ir.rootExprId, 16);
});

test("prepareSuperoptReplay rejects malformed proposals, operands, and IR evidence", () => {
  assert.throws(() => prepareSuperoptReplay(null), /Expected an object/);
  assert.throws(() => prepareSuperoptReplay([]), /Expected an object/);
  assert.throws(() => prepareSuperoptReplay({ schema_version: "bad" }), /Unsupported superoptimizer proposal schema/);

  const badTrace = makeSquareProposal("3");
  badTrace.rewrite_trace.format = "other";
  assert.throws(() => prepareSuperoptReplay(badTrace), /Unsupported compact square certificate/);

  const badSteps = makeSquareProposal("3");
  badSteps.rewrite_trace.steps = ["L||\u2192#0", "R||\u2192#0"];
  assert.throws(() => prepareSuperoptReplay(badSteps), /Unsupported compact square certificate/);

  const badDigest = makeSquareProposal("3");
  badDigest.rewrite_trace.digest = "0".repeat(64);
  assert.throws(() => prepareSuperoptReplay(badDigest), /Compact certificate digest mismatch/);

  const badSrcFormat = makeSquareProposal("3");
  badSrcFormat.candidate_lean_source = "theorem foo : 1 = 1 := rfl\n";
  assert.throws(() => prepareSuperoptReplay(badSrcFormat), /Unsupported square candidate source/);

  const oversizedSrc = makeSquareProposal("3");
  oversizedSrc.candidate_lean_source = "x".repeat(70000);
  assert.throws(() => prepareSuperoptReplay(oversizedSrc), /Missing or oversized candidate source/);

  const nonCanonical = makeSquareProposal("3");
  nonCanonical.candidate_lean_source = nonCanonical.candidate_lean_source.replace("Nat.pow_two 3", "Nat.pow_two  3");
  assert.throws(() => prepareSuperoptReplay(nonCanonical), /Candidate source differs from the certified square/);

  // Non-square Nat.pow x 3 and mismatched Nat.mul 3 4
  const nonSquarePow = makeSquareProposal("3");
  nonSquarePow.candidate_lean_source =
    "import Init\n\ndef candidate : Nat := (Nat.mul 3 3)\n" +
    "theorem candidate_replay : (Nat.pow 3 3) = candidate := Nat.pow_two 3\n";
  assert.throws(() => prepareSuperoptReplay(nonSquarePow), /Certificate endpoints do not describe a square/);

  const mismatchedMul = makeSquareProposal("3");
  mismatchedMul.candidate_lean_source =
    "import Init\n\ndef candidate : Nat := (Nat.mul 3 4)\n" +
    "theorem candidate_replay : (Nat.pow 3 2) = candidate := Nat.pow_two 3\n";
  assert.throws(() => prepareSuperoptReplay(mismatchedMul), /Square endpoints use different operands/);

  // parseNat operator/arity/depth rejections
  const badOp = makeSquareProposal("3");
  badOp.candidate_lean_source =
    "import Init\n\ndef candidate : Nat := (Nat.mul (Nat.bad 1 2) (Nat.bad 1 2))\n" +
    "theorem candidate_replay : (Nat.pow (Nat.bad 1 2) 2) = candidate := Nat.pow_two (Nat.bad 1 2)\n";
  assert.throws(() => prepareSuperoptReplay(badOp), /Unsupported square operand operator/);

  let deep = "1";
  for (let i = 0; i < 52; i++) deep = `(Nat.succ ${deep})`;
  const tooDeep = makeSquareProposal(deep);
  assert.throws(() => prepareSuperoptReplay(tooDeep), /Unsupported square operand depth/);

  // IR evidence rejections
  const { proposal, irEvidence, bundleObj, exportLines } = makeIREvidenceFixtures();
  assert.throws(
    () => prepareSuperoptReplay(proposal, { ...irEvidence, bundleJson: "{}" }),
    /IR bundle digest mismatch/,
  );

  const badBvar = { ...bundleObj, unresolved_bvar_count: 1 };
  const badBvarJson = JSON.stringify(badBvar);
  assert.throws(
    () => prepareSuperoptReplay({ ...proposal, ir_bundle_sha256: sha256(badBvarJson) }, { ...irEvidence, bundleJson: badBvarJson }),
    /Unsupported IR schema, entry, or root role/,
  );

  const badProv = { ...bundleObj, provenance: { ...bundleObj.provenance, source_sha256: "0".repeat(64) } };
  const badProvJson = JSON.stringify(badProv);
  assert.throws(
    () => prepareSuperoptReplay({ ...proposal, ir_bundle_sha256: sha256(badProvJson) }, { ...irEvidence, bundleJson: badProvJson }),
    /IR provenance digest or version mismatch/,
  );

  const badSubdag = {
    ...bundleObj,
    subdag_nodes: bundleObj.subdag_nodes.map((n) => (n.id === 3 ? { ...n, nat_val: "9" } : n)),
  };
  const badSubdagJson = JSON.stringify(badSubdag);
  assert.throws(
    () => prepareSuperoptReplay({ ...proposal, ir_bundle_sha256: sha256(badSubdagJson) }, { ...irEvidence, bundleJson: badSubdagJson }),
    /IR root disagrees with the proposal expression/,
  );

  // Raw export errors: version, missing prefix, duplicate ID
  const badExportVer = [
    JSON.stringify({ meta: { lean: { version: "4.0.0" }, exporter: { version: "3.1.0" }, format: { version: "3.1.0" } } }),
    ...exportLines.slice(1),
  ].join("\n") + "\n";
  const bVer = { ...bundleObj, provenance: { ...bundleObj.provenance, export_sha256: sha256(badExportVer) } };
  const bVerJson = JSON.stringify(bVer);
  assert.throws(
    () => prepareSuperoptReplay({ ...proposal, ir_bundle_sha256: sha256(bVerJson) }, { ...irEvidence, bundleJson: bVerJson, exportNdjson: badExportVer }),
    /Unsupported raw export version/,
  );

  const missingPrefix = [
    exportLines[0],
    JSON.stringify({ in: 1, str: { pre: 99, str: "Demo" } }),
  ].join("\n") + "\n";
  const bPref = { ...bundleObj, provenance: { ...bundleObj.provenance, export_sha256: sha256(missingPrefix) } };
  const bPrefJson = JSON.stringify(bPref);
  assert.throws(
    () => prepareSuperoptReplay({ ...proposal, ir_bundle_sha256: sha256(bPrefJson) }, { ...irEvidence, bundleJson: bPrefJson, exportNdjson: missingPrefix }),
    /Missing export name prefix/,
  );

  const dupId = [
    exportLines[0],
    exportLines[1],
    exportLines[1],
  ].join("\n") + "\n";
  const bDup = { ...bundleObj, provenance: { ...bundleObj.provenance, export_sha256: sha256(dupId) } };
  const bDupJson = JSON.stringify(bDup);
  assert.throws(
    () => prepareSuperoptReplay({ ...proposal, ir_bundle_sha256: sha256(bDupJson) }, { ...irEvidence, bundleJson: bDupJson, exportNdjson: dupId }),
    /Duplicate export record ID/,
  );
});

test("lean_superopt_replay MCP tool enforces Lean 4.33.1 context and verifies kernel axiom output", async () => {
  assert.ok(TOOL_DEFINITIONS.some((t) => t.name === "lean_superopt_replay"));
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "superopt-replay-mcp-"));
  try {
    const proposal = makeSquareProposal("3", "pow_to_mul");

    const srvNoCtx = new McpServer(tmpDir);
    await assert.rejects(
      srvNoCtx.executeTool("lean_superopt_replay", { proposal }),
      /environment_unavailable: admit Lean 4\.33\.1/,
    );
    srvNoCtx.dispose();

    const binDir = path.join(tmpDir, "bin");
    fs.mkdirSync(binDir, { recursive: true });
    const fakeLean = path.join(binDir, "lean");
    const modRoot = path.join(tmpDir, "mods");
    fs.mkdirSync(modRoot, { recursive: true });

    const writeFakeLean = (axiomLine) => {
      fs.writeFileSync(
        fakeLean,
        [
          "#!/bin/sh",
          'if [ "$1" = "--version" ]; then',
          `  echo "Lean (version ${SUPEROPT_REPLAY_LEAN_VERSION}, x86_64)"`,
          "  exit 0",
          "fi",
          "cat >/dev/null",
          `echo "'${SUPEROPT_REPLAY_SYMBOL}' ${axiomLine}"`,
        ].join("\n"),
        { mode: 0o755 },
      );
    };

    writeFakeLean("depends on axioms: [propext]");
    const srvWrongVer = new McpServer(tmpDir, {
      compilerPath: fakeLean,
      targetVersion: "4.35.0",
      moduleRoots: [modRoot],
    });
    await assert.rejects(
      srvWrongVer.executeTool("lean_superopt_replay", { proposal }),
      /environment_unavailable: admit Lean 4\.33\.1/,
    );
    srvWrongVer.dispose();

    const srvPass = new McpServer(tmpDir, {
      compilerPath: fakeLean,
      targetVersion: SUPEROPT_REPLAY_LEAN_VERSION,
      moduleRoots: [modRoot],
    });
    const passRes = JSON.parse(await srvPass.executeTool("lean_superopt_replay", { proposal }));
    assert.equal(passRes.checked, true);
    assert.equal(passRes.passed, true);
    assert.deepEqual(passRes.axioms, ["propext"]);
    assert.equal(passRes.direction, "pow_to_mul");
    assert.equal(passRes.scope, "closed_square_equality");
    assert.equal(passRes.ir_provenance_checked, false);
    assert.equal(passRes.source_export_rebuilt, false);
    assert.equal(passRes.promotion_eligible, false);
    srvPass.dispose();

    writeFakeLean("depends on axioms: [propext, sorryAx]");
    const srvFail = new McpServer(tmpDir, {
      compilerPath: fakeLean,
      targetVersion: SUPEROPT_REPLAY_LEAN_VERSION,
      moduleRoots: [modRoot],
    });
    const failRes = JSON.parse(await srvFail.executeTool("lean_superopt_replay", { proposal }));
    assert.equal(failRes.checked, true);
    assert.equal(failRes.passed, false);
    assert.ok(failRes.axioms.includes("sorryAx"));
    srvFail.dispose();
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});
