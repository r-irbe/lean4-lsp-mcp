// test_proof_fidelity_audit.mjs
// Unit tests for auditLeanProofFidelity verifying 100% detection of all 7 defect patterns
// and 0 false positives on well-formed theorems.
// Scoped Unicode policy (INV-001; typographic-free by default).

import { describe, it } from "node:test";
import * as assert from "node:assert/strict";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { auditLeanProofFidelity } from "../src/proof_fidelity_audit.ts";
import { McpServer, TOOL_DEFINITIONS } from "../src/index.ts";

describe("auditLeanProofFidelity - 7 Defect Detectors & Clean Theorem Baseline", () => {
  it("detects all 7 specification and vacuity defect classes with line numbers and remediation hints", () => {
    const defectiveSource = [
      "-- 1. HYPOTHESIS_ECHO",
      "theorem defect_echo (x : Nat) (h : x > 10) : x > 10 := by",
      "  exact h",
      "",
      "-- 2. REFLEXIVE_TAUTOLOGY",
      "theorem defect_refl (a b : Nat) : a + b = a + b := by",
      "  rfl",
      "",
      "-- 3. NAT_NONNEG_TRIVIALITY",
      "theorem defect_nat_nonneg (a b : Nat) : a - b >= 0 := by",
      "  omega",
      "",
      "-- 4. NAT_SUB_UNGUARDED",
      "theorem defect_nat_sub (a b : Nat) : a - b + b = a := by",
      "  omega",
      "",
      "-- 5. UNUSED_UNDERSCORE_HYP",
      "theorem defect_unused (a : Nat) (_h : a > 0) : a + 0 = a := by",
      "  omega",
      "",
      "-- 6. MISALIGNED_DOCSTRING",
      "/-- Establishes Kuratowski planarity and Byzantine quorum safety across 8 nibbles. -/",
      "theorem defect_docstring (n : Nat) : n = n := by",
      "  rfl",
      "",
      "-- 7. ONE_WAY_BOOL_CHECKER",
      "def isPositiveNat (n : Nat) : Bool := n > 0",
      "theorem isPositiveNat_sound (n : Nat) (h : isPositiveNat n = true) : n > 0 := by",
      "  decide",
    ].join("\n");

    const report = auditLeanProofFidelity(defectiveSource);
    assert.equal(report.clean, false);
    assert.ok(report.countsByKind.HYPOTHESIS_ECHO >= 1, "Expected HYPOTHESIS_ECHO");
    assert.ok(report.countsByKind.REFLEXIVE_TAUTOLOGY >= 1, "Expected REFLEXIVE_TAUTOLOGY");
    assert.ok(report.countsByKind.NAT_NONNEG_TRIVIALITY >= 1, "Expected NAT_NONNEG_TRIVIALITY");
    assert.ok(report.countsByKind.NAT_SUB_UNGUARDED >= 1, "Expected NAT_SUB_UNGUARDED");
    assert.ok(report.countsByKind.UNUSED_UNDERSCORE_HYP >= 1, "Expected UNUSED_UNDERSCORE_HYP");
    assert.ok(report.countsByKind.MISALIGNED_DOCSTRING >= 1, "Expected MISALIGNED_DOCSTRING");
    assert.ok(report.countsByKind.ONE_WAY_BOOL_CHECKER >= 1, "Expected ONE_WAY_BOOL_CHECKER");

    for (const d of report.diagnostics) {
      assert.ok(d.line > 0, "Diagnostic must have positive 1-based line number");
      assert.ok(d.theoremName.length > 0, "Diagnostic must record theoremName");
      assert.ok(d.remediationHint.length > 0, "Diagnostic must include remediationHint");
    }
  });

  it("produces 0 false positives on well-formed theorems and bidirectional iff checkers", () => {
    const cleanSource = [
      "/-- Subtraction cancellation when guarded by `b <= a`. -/",
      "theorem sub_add_cancel_guarded (a b : Nat) (h : b <= a) : a - b + b = a := by",
      "  omega",
      "",
      "/-- Strict positivity propagation from `x > 1`. -/",
      "theorem gt_zero_of_gt_one (x : Nat) (h : x > 1) : x > 0 := by",
      "  omega",
      "",
      "def checkThreshold (n : Nat) : Bool := decide (n >= 10)",
      "",
      "/-- Necessity and sufficiency (`<->`) characterization for `checkThreshold`. -/",
      "theorem checkThreshold_iff (n : Nat) : checkThreshold n = true <-> n >= 10 := by",
      "  simp [checkThreshold]",
    ].join("\n");

    const report = auditLeanProofFidelity(cleanSource);
    assert.equal(report.clean, true, `Expected 0 diagnostics, got: ${JSON.stringify(report.diagnostics)}`);
    assert.equal(report.diagnostics.length, 0);
  });

  it("handles hypothesis-embedded Nat subtraction, additive guards, and implicit underscore binders", () => {
    const edgeSource = [
      "theorem sub_in_hyp (a b : Nat) (h : a - b = 3) : a >= 3 := by omega",
      "theorem sub_add_guard (a b : Nat) (h : b + 1 <= a) : a - b >= 1 := by omega",
      "theorem implicit_under {a : Nat} {_h : a > 0} (b : Nat) : b + 0 = b := by omega",
    ].join("\n");
    const report = auditLeanProofFidelity(edgeSource);
    const subDiags = report.diagnostics.filter((d) => d.kind === "NAT_SUB_UNGUARDED");
    assert.equal(subDiags.length, 1);
    assert.equal(subDiags[0].theoremName, "sub_in_hyp");
    const underDiags = report.diagnostics.filter((d) => d.kind === "UNUSED_UNDERSCORE_HYP");
    assert.equal(underDiags.length, 1);
    assert.equal(underDiags[0].theoremName, "implicit_under");
  });

  it("ignores function-application tokens across - and recognizes equality/additive/strict-lt guards", () => {
    const fpSource = [
      "theorem fn_app_sub (numStages n : Nat) (h_stages : numStages >= 2) (h_n : n > 0) :",
      "    unfusedGlobalMemOps numStages n - fusedGlobalMemOps n = 2 * (numStages - 1) * n := by omega",
      "theorem int_cast_sub (pp pn : Nat) :",
      "    ternaryDot pp pn = (Int.ofNat pp - Int.ofNat pn) := by rfl",
      "theorem eq_guard_sub (s1 s2 : Nat) (h_eq : s1 = s2) : s1 - s2 = 0 := by omega",
      "theorem add_sum_guard (visited culled total : Nat) (h_part : visited + culled = total) :",
      "    total - culled = visited := by omega",
      "theorem strict_lt_guard (i h_read : Nat) (hi : i < h_read) : i <= h_read - 1 := by omega",
    ].join("\n");
    const report = auditLeanProofFidelity(fpSource);
    const subDiags = report.diagnostics.filter((d) => d.kind === "NAT_SUB_UNGUARDED");
    assert.equal(subDiags.length, 0, `Expected 0 NAT_SUB_UNGUARDED, got: ${JSON.stringify(subDiags)}`);
  });

  it("exposes configPath on lean_metrics schema and forwards it in proof_fidelity / kernel_audit", async () => {
    const metricsDef = TOOL_DEFINITIONS.find((t) => t.name === "lean_metrics");
    assert.ok(metricsDef, "Expected lean_metrics in TOOL_DEFINITIONS");
    assert.equal(
      metricsDef.inputSchema?.properties?.configPath?.type,
      "string",
      "Expected lean_metrics inputSchema.properties.configPath to have type 'string'",
    );

    const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "lean-fidelity-cfg-"));
    try {
      const projDir = path.join(tmpDir, "proj");
      const cfgDir = path.join(tmpDir, "external-cfg");
      fs.mkdirSync(projDir, { recursive: true });
      fs.mkdirSync(cfgDir, { recursive: true });

      const leanFile = path.join(projDir, "Sample.lean");
      fs.writeFileSync(
        leanFile,
        [
          "theorem custom_route_target (CustomFidelityMarker : Nat) : CustomFidelityMarker = CustomFidelityMarker := by",
          "  rfl",
        ].join("\n"),
        "utf-8",
      );

      const customConfigPath = path.join(cfgDir, "custom-lean-project.toml");
      fs.writeFileSync(
        customConfigPath,
        [
          "[rules]",
          "no_grind = true",
          "",
          "[[altproof.tactics]]",
          'name = "custom_fidelity_tac"',
          'replacement = "by custom_fidelity_tac"',
          'route = "custom-fidelity-route"',
          'match = "CustomFidelityMarker"',
          'summary = "Close via custom_fidelity_tac"',
          "",
        ].join("\n"),
        "utf-8",
      );

      const server = new McpServer(projDir);

      const withoutCfg = JSON.parse(
        await server.executeTool("lean_metrics", {
          action: "proof_fidelity",
          target: leanFile,
          profile: "default",
          format: "json",
        }),
      );
      assert.equal(
        withoutCfg.wasmDiagnostics.some((d) => d.operator === "custom_fidelity_tac"),
        false,
        "Baseline without configPath must not emit custom_fidelity_tac",
      );

      const withCfgFidelity = JSON.parse(
        await server.executeTool("lean_metrics", {
          action: "proof_fidelity",
          target: leanFile,
          profile: "default",
          configPath: customConfigPath,
          format: "json",
        }),
      );
      assert.ok(
        withCfgFidelity.wasmDiagnostics.some((d) => d.operator === "custom_fidelity_tac"),
        `Expected proof_fidelity with configPath to emit custom_fidelity_tac, got: ${JSON.stringify(withCfgFidelity.wasmDiagnostics)}`,
      );

      const withCfgKernel = JSON.parse(
        await server.executeTool("lean_metrics", {
          action: "kernel_audit",
          target: leanFile,
          profile: "default",
          configPath: customConfigPath,
        }),
      );
      assert.ok(
        withCfgKernel.wasmDiagnostics.some((d) => d.operator === "custom_fidelity_tac"),
        `Expected kernel_audit with configPath to emit custom_fidelity_tac, got: ${JSON.stringify(withCfgKernel.wasmDiagnostics)}`,
      );
    } finally {
      fs.rmSync(tmpDir, { recursive: true, force: true });
    }
  });
});
