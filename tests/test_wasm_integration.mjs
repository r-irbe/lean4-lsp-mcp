// packages/lean-analysis/tests/test_wasm_integration.mjs
// Verifies real WASM engine integration with packages/lean-analysis
// Scoped Unicode policy (INV-001; typographic-free by default).

import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import zlib from "node:zlib";
import { fileURLToPath } from "node:url";
import {
  LeanAbstractInterpreter,
  diagnoseLeanSourceWasm,
  getLoadedWasmResourceCount,
  loadWasmResources,
  syncWasmProjectConfig,
} from "../src/abstract_interpreter.ts";

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);

console.log("Starting Real Lean WASM Engine Integration Test...");

const wasmPath = path.resolve(__dirname, "../data/lean_analyzer.wasm");
assert.ok(fs.existsSync(wasmPath), `WASM binary missing at ${wasmPath}`);

const wasmBytes = fs.readFileSync(wasmPath);
const wasmGzipBytes = zlib.gzipSync(wasmBytes, { level: 9 }).length;
assert.ok(wasmBytes.length > 0 && wasmBytes.length <= 163840, `WASM binary size ${wasmBytes.length} outside (0, 163840]`);
assert.ok(wasmGzipBytes > 0 && wasmGzipBytes <= 65536, `WASM gzip size ${wasmGzipBytes} outside (0, 65536]`);
console.log(`  [INFO] Loaded lean_analyzer.wasm (${wasmBytes.length} bytes raw, ${wasmGzipBytes} bytes gzip)`);

const interp = new LeanAbstractInterpreter();
assert.equal(interp.isUsingWasm(), true, "Expected default LeanAbstractInterpreter() to auto-load WASM engine");
const synthDefault = interp.synthesizeTerminationDecreasingBy(-1, 1);
assert.equal(synthDefault.decreasingBy, "by omega");
assert.deepEqual(synthDefault.alternatives, ["by omega"]);
const synthCustom = interp.synthesizeTerminationDecreasingBy(-1, 1, { enableCustomProjectTactics: true });
assert.deepEqual(synthCustom.alternatives, ["by omega", "by scaled_omega"]);

const loaded = await interp.loadWasmEngine(new Uint8Array(wasmBytes));
assert.equal(loaded, true, "Failed to instantiate WebAssembly engine");

// Directly test exported WASM functions
const wasmModule = await WebAssembly.instantiate(wasmBytes, {});
const exports = wasmModule.instance.exports;

assert.equal(typeof exports.lean_analyzer_version, "function");
assert.equal(exports.lean_analyzer_version(), 100);

// Zero (1) | Positive (2) = NonNegative (3)
const joined = exports.lean_analyzer_join_signs(1, 2);
assert.equal(joined, 3);
console.log("  [PASS] WASM Bitset Lattice Join Execution (1 cycle)");

// NonNegative (3) & Positive (2) = Positive (2)
const met = exports.lean_analyzer_meet_signs(3, 2);
assert.equal(met, 2);
console.log("  [PASS] WASM Bitset Lattice Meet Execution (1 cycle)");

// Test fast ilean parsing via WASM (if an optional sample path is provided via LEAN_ILEAN_SAMPLE)
const ileanSamplePath = process.env.LEAN_ILEAN_SAMPLE || "";
if (ileanSamplePath && fs.existsSync(ileanSamplePath)) {
  const ileanContent = fs.readFileSync(ileanSamplePath);
  const memory = exports.memory;
  const scratchPtr = exports.lean_analyzer_get_scratch_ptr();
  const scratchCapacity = exports.lean_analyzer_get_scratch_len();

  assert.ok(ileanContent.length <= scratchCapacity, "ilean sample exceeds scratch capacity");

  const scratchView = new Uint8Array(memory.buffer, scratchPtr, ileanContent.length);
  scratchView.set(ileanContent);

  // Allocate 4 u32s for out metadata: [version, decls_count, imports_count, refs_count]
  const metaOffset = scratchPtr + Math.ceil((ileanContent.length + 16) / 16) * 16;
  const parseOk = exports.lean_analyzer_parse_ilean_meta(
    scratchPtr,
    ileanContent.length,
    metaOffset,
    metaOffset + 4,
    metaOffset + 8,
    metaOffset + 12
  );
  const metaView = new Uint32Array(memory.buffer, metaOffset, 4);

  assert.equal(parseOk, 1, "Failed to parse ilean in WASM");
  assert.equal(metaView[0], 5, "ILean version should be 5");
  assert.ok(metaView[1] >= 1, "Expected at least 1 declaration");
  console.log(`  [PASS] WASM .ilean Parse: Version ${metaView[0]}, ${metaView[1]} decls, ${metaView[2]} imports, ${metaView[3]} references`);
}

// Test WASM-backed LeanAbstractInterpreter methods (Waves 1-5)
const wasmReduced = interp.reduceState({
  sign: "NON_NEGATIVE",
  interval: { min: 10, max: 22 },
  congruence: { stride: 5, offset: 3 },
  isDeterministic: true,
  purity: "PURE"
});
assert.deepEqual(wasmReduced.interval, { min: 13, max: 18 });
assert.deepEqual(wasmReduced.congruence, { stride: 5, offset: 3 });

const wasmLand = interp.evalExpr({
  op: "Nat.land",
  args: [{ value: 15 }, { value: 6 }]
});
assert.deepEqual(wasmLand.interval, { min: 6, max: 6 });

assert.equal(interp.checkZoneSubDecreasing(-1, 1), "TRUE");
assert.equal(interp.checkZoneSubDecreasing(-1, 0), "FALSE");
console.log("  [PASS] WASM-Accelerated Granger Reduction, Bitwise Interval & Zone Termination");

const wasmOct = interp.reduceOctagonTwoVars(
  { min: 30, max: 100 },
  { min: 0, max: 100 },
  100,
  100
);
assert.ok(wasmOct !== null);
assert.deepEqual(wasmOct[0], { min: 30, max: 100 });
assert.deepEqual(wasmOct[1], { min: 0, max: 70 });

const wasmOctEven = interp.reduceOctagonTwoVars(
  { min: 0, max: 100 },
  { min: 0, max: 100 },
  0,
  5,
  2
);
assert.ok(wasmOctEven !== null);
assert.equal(wasmOctEven[0].max, 3);
console.log("  [PASS] WASM-Accelerated Wave 6 Octagon Relational Domain & Integer Strong Closure");

const wasmWeighted = interp.reduceWeightedLinearTwoVars(
  2,
  3,
  100,
  100,
  { min: 10, max: 100 },
  { min: 0, max: 100 }
);
assert.ok(wasmWeighted !== null);
assert.deepEqual(wasmWeighted[0], { min: 11, max: 50 });
assert.deepEqual(wasmWeighted[1], { min: 0, max: 26 });
console.log("  [PASS] WASM-Accelerated Wave 9 Weighted Linear / Karr Affine Conservation");


const fullBufDiags = diagnoseLeanSourceWasm(
  "def fastDiv (x : Nat) : Nat := x / 64\ntheorem refl_thm (x : Nat) : x = x := by rfl\n",
  1
);
assert.ok(fullBufDiags.some((d) => d.code === "KERNEL-LAW-14"), "Expected KERNEL-LAW-14 from diagnoseLeanSourceWasm");
assert.ok(fullBufDiags.some((d) => d.code === "FIDELITY-02"), "Expected FIDELITY-02 from diagnoseLeanSourceWasm");
const reflDiag = fullBufDiags.find((d) => d.code === "FIDELITY-02");
assert.ok(reflDiag, "Expected FIDELITY-02 diagnostic");
assert.ok(!reflDiag.hint.includes("eval_nat%"), "Default profile must not recommend custom eval_nat% macro");
assert.ok(!reflDiag.hint.includes("fast_decide"), "Default profile must not recommend custom fast_decide tactic");

const kernelDiags = diagnoseLeanSourceWasm(
  "def step (x : Nat) : Nat := by\n  let y := x + 1\n  exact y\ndef nextDef : Nat := 1\n",
  1
);
assert.ok(kernelDiags.some((d) => d.code === "KERNEL-LAW-01"), "Expected KERNEL-LAW-01 for let inside by-block followed by top-level def");
assert.ok(fullBufDiags.every((d) => d.evidenceTier === "sound_static" || d.evidenceTier === "heuristic_advisory"), "Expected evidenceTier on every WasmSourceDiagnostic");
const soundDiag = diagnoseLeanSourceWasm("theorem sub_thm (a b : Nat) : a - b + b = a := by omega\n", 1).find((d) => d.code === "SOUND-01");
assert.equal(soundDiag?.evidenceTier, "sound_static");

const utf16Header = "theorem bits (\u{1D553} : BitVec 8) : \u{1D553} \u2192 \u{1D553} = \u{1D553} := by rfl";
const utf16Diags = diagnoseLeanSourceWasm(`${utf16Header}\r\n`, 1);
const utf16BvDiag = utf16Diags.find((d) => d.altproofRoute === "bv_decide");
assert.ok(utf16BvDiag, "Expected ALTPROOF-ROUTE bv_decide diagnostic for UTF-16 header");
assert.deepEqual(utf16BvDiag.range, [0, 0, 0, utf16Header.length]);

const utf16CapSource = `theorem bits (${" ".repeat(65)}\u{1D553} : BitVec 8) : x = x := by rfl\r\n`;
const utf16CapDiags = diagnoseLeanSourceWasm(utf16CapSource, 1);
const utf16CapBvDiag = utf16CapDiags.find((d) => d.altproofRoute === "bv_decide");
assert.ok(utf16CapBvDiag, "Expected ALTPROOF-ROUTE bv_decide diagnostic at 80-code-unit surrogate boundary");
assert.deepEqual(utf16CapBvDiag.range, [0, 0, 0, 79]);
const restrictedRoute = fullBufDiags.find((d) => d.code === "KERNEL-LAW-14");
assert.ok(restrictedRoute.hint.includes("Offline discovery only"), "SAIR advice must qualify forbidden proof routes");
assert.equal(restrictedRoute.altproofRoute, "bv_decide", "route identity remains compatible");
const automaticRoute = diagnoseLeanSourceWasm("namespace Submission\ndef f (n : Nat) := n / 64\nend Submission\n", 0)
  .find((d) => d.code === "KERNEL-LAW-14");
assert.ok(automaticRoute.hint.includes("Offline discovery only"), "automatic SAIR detection must enforce the same policy");
for (const [prefix, expectedSair] of [
  ["def marker := eval_nat% 1\n", true],
  ["-- eval_nat% 1\n", false],
  ['def marker := "eval_nat% 1"\n', false],
  ["import Lean.Meta\ndef marker := eval_nat% 1\n", false],
]) {
  const route = diagnoseLeanSourceWasm(prefix + "theorem bits (x : BitVec 8) : x &&& x = x := by rfl\n", 0)
    .find((d) => d.altproofRoute === "bv_decide");
  assert.ok(route, "expected bitvector diagnostic");
  assert.equal(route.hint.includes("Offline discovery only"), expectedSair, `marker: ${prefix}`);
}
// Use an independent WASM instance so custom registry state cannot leak to other cases.
const customExports = new WebAssembly.Instance(new WebAssembly.Module(wasmBytes), {}).exports;
function customInput(text) {
  const bytes = new TextEncoder().encode(text);
  const ptr = customExports.lean_analyzer_get_scratch_ptr();
  assert.ok(bytes.length <= customExports.lean_analyzer_get_scratch_len());
  new Uint8Array(customExports.memory.buffer, ptr, bytes.length).set(bytes);
  return [ptr, bytes.length];
}
const customConfig = '[[altproof.tactics]]\nname = "project_bits"\nroute = "custom-route"\nmatch = "Nat.succ"\nreplacement = "by bv_decide"\nsummary = "custom rule"\n';
assert.ok(customExports.lean_analyzer_load_resources_json(...customInput(customConfig)) > 0);
for (const [profile, expectedSair] of [[1, true], [0, false]]) {
  const length = customExports.lean_analyzer_diagnose_utf8(...customInput("theorem project_example (n : Nat) : Nat.succ n = n + 1 := by rfl\n"), profile);
  const text = new TextDecoder().decode(new Uint8Array(customExports.memory.buffer, customExports.lean_analyzer_result_ptr(), length));
  const custom = text.split("\n").find(line => line.endsWith("\tcustom-route"));
  assert.ok(custom?.includes("by bv_decide"));
  assert.equal(custom.includes("Offline discovery only"), expectedSair);
}
console.log("  [PASS] WASM Full-Buffer UTF-8 Source Diagnostics (lean_analyzer_diagnose_utf8)");

// Test KnownBits64 transfer function in WASM
assert.equal(typeof exports.lean_analyzer_known_bits64_add, "function");
const kbMemory = exports.memory;
const kbScratch = exports.lean_analyzer_get_scratch_ptr();
const kbOutZero = kbScratch + 64;
const kbOutOne = kbScratch + 72;
const kbRc = exports.lean_analyzer_known_bits64_add(
  BigInt.asUintN(64, ~10n),
  10n,
  BigInt.asUintN(64, ~5n),
  5n,
  kbOutZero,
  kbOutOne
);
assert.equal(kbRc, 1);
const kbView = new BigUint64Array(kbMemory.buffer, kbOutZero, 2);
assert.equal(kbView[0], BigInt.asUintN(64, ~15n), "Expected exact KnownBits64 known_zero for 10 + 5 = 15");
assert.equal(kbView[1], 15n, "Expected exact KnownBits64 sum 10 + 5 = 15");
console.log("  [PASS] WASM KnownBits64 Abstract Domain Transfer (lean_analyzer_known_bits64_add)");

// Test M4.1 resource loading (no_grind = true, [[altproof.tactics]], "{}" reset, syncWasmProjectConfig)
{
  const customInst = wasmModule.instance;
  const baselineCount = getLoadedWasmResourceCount(customInst);
  assert.ok(baselineCount > 0, "Expected compiled-in default resource entries");

  const grindMarkerSrc = "theorem g (MyGrindMarker : Nat) : MyGrindMarker = MyGrindMarker := by rfl\n";
  const ringMarkerSrc = "theorem r (MyRingMarker : Nat) : MyRingMarker = MyRingMarker := by rfl\n";

  // 1. [[altproof.tactics]] without no_grind emits my_grind_tac (replacement = "by grind") route under profileMode=0
  const loadedWithGrind = loadWasmResources(
    '[[altproof.tactics]]\nname = "my_grind_tac"\nreplacement = "by grind"\nroute = "eqsat-congruence-closure"\nmatch = "MyGrindMarker"\nsummary = "Close via grind"\n\n[[altproof.tactics]]\nname = "custom_ring_tac"\nreplacement = "by custom_ring_tac"\nroute = "custom-ring"\nmatch = "MyRingMarker"\nsummary = "Use custom_ring_tac"\n',
    customInst,
  );
  assert.ok(loadedWithGrind >= baselineCount + 2, `Expected custom tactics to increment count (${loadedWithGrind} vs ${baselineCount})`);
  assert.equal(getLoadedWasmResourceCount(customInst), loadedWithGrind);

  const emittedGrind = diagnoseLeanSourceWasm(grindMarkerSrc, 0, customInst);
  assert.ok(
    emittedGrind.some((d) => d.code === "ALTPROOF-ROUTE" && d.operator === "my_grind_tac"),
    `Expected [[altproof.tactics]] my_grind_tac to match when no_grind is unset, got: ${JSON.stringify(emittedGrind)}`,
  );

  // 2. Adding [rules] no_grind = true suppresses my_grind_tac while keeping non-grind custom_ring_tac
  const loadedNoGrind = loadWasmResources(
    '[rules]\nno_grind = true\n\n[[altproof.tactics]]\nname = "my_grind_tac"\nreplacement = "by grind"\nroute = "eqsat-congruence-closure"\nmatch = "MyGrindMarker"\nsummary = "Close via grind"\n\n[[altproof.tactics]]\nname = "custom_ring_tac"\nreplacement = "by custom_ring_tac"\nroute = "custom-ring"\nmatch = "MyRingMarker"\nsummary = "Use custom_ring_tac"\n',
    customInst,
  );
  assert.ok(loadedNoGrind >= baselineCount + 2);
  assert.equal(
    diagnoseLeanSourceWasm(grindMarkerSrc, 0, customInst).some((d) => d.operator === "my_grind_tac"),
    false,
    "Expected no_grind = true to suppress grind custom tactic recommendation",
  );
  assert.ok(
    diagnoseLeanSourceWasm(ringMarkerSrc, 0, customInst).some((d) => d.operator === "custom_ring_tac"),
    "Expected non-grind custom tactic custom_ring_tac to remain active under no_grind = true",
  );

  // 3. "{}" reset clears custom tactics and restores baseline count
  const resetCount = loadWasmResources("{}", customInst);
  assert.equal(resetCount, baselineCount, 'Expected "{}" reset to restore baseline resource count');
  assert.equal(
    diagnoseLeanSourceWasm(ringMarkerSrc, 0, customInst).some((d) => d.operator === "custom_ring_tac"),
    false,
    'Expected "{}" reset to clear custom_ring_tac',
  );

  // 4. syncWasmProjectConfig loads lean-project.toml and resets via "{}" when switching to unconfigured dir
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "wasm-sync-cfg-"));
  try {
    const projWithCfg = path.join(tmpDir, "with-cfg");
    const projNoCfg = path.join(tmpDir, "no-cfg");
    fs.mkdirSync(projWithCfg, { recursive: true });
    fs.mkdirSync(projNoCfg, { recursive: true });
    fs.writeFileSync(
      path.join(projWithCfg, "lean-project.toml"),
      '[rules]\nno_grind = true\n\n[[altproof.tactics]]\nname = "custom_ring_tac"\nreplacement = "by custom_ring_tac"\nroute = "custom-ring"\nmatch = "MyRingMarker"\nsummary = "Use custom_ring_tac"\n',
      "utf-8",
    );

    const syncedCfg = syncWasmProjectConfig(projWithCfg, undefined, customInst);
    assert.equal(syncedCfg.noGrind, true);
    assert.ok(syncedCfg.configPath && syncedCfg.configPath.endsWith("lean-project.toml"));
    assert.ok(
      diagnoseLeanSourceWasm(ringMarkerSrc, 0, customInst).some((d) => d.operator === "custom_ring_tac"),
      "syncWasmProjectConfig must load [[altproof.tactics]] from lean-project.toml",
    );

    const syncedReset = syncWasmProjectConfig(projNoCfg, undefined, customInst);
    assert.equal(syncedReset.configPath, null);
    assert.equal(syncedReset.noGrind, false);
    assert.equal(getLoadedWasmResourceCount(customInst), baselineCount);
    assert.equal(
      diagnoseLeanSourceWasm(ringMarkerSrc, 0, customInst).some((d) => d.operator === "custom_ring_tac"),
      false,
      "syncWasmProjectConfig must reset WASM registry via '{}' when switching to project without config",
    );

    // 5. Oversized (> scratchLen) lean-project.toml must NOT poison wasmLoadedBundleCache on repeated calls
    const syncedBeforeOversize = syncWasmProjectConfig(projWithCfg, undefined, customInst);
    assert.ok(syncedBeforeOversize.loadedEntries >= baselineCount + 1);
    assert.ok(
      diagnoseLeanSourceWasm(ringMarkerSrc, 0, customInst).some((d) => d.operator === "custom_ring_tac"),
      "Expected custom_ring_tac before switching to oversized config",
    );

    const projOversized = path.join(tmpDir, "oversized-cfg");
    fs.mkdirSync(projOversized, { recursive: true });
    const scratchLen = exports.lean_analyzer_get_scratch_len() >>> 0;
    const oversizedToml =
      '[rules]\nno_grind = true\n\n# ' + "x".repeat(scratchLen + 4096) + "\n";
    fs.writeFileSync(path.join(projOversized, "lean-project.toml"), oversizedToml, "utf-8");

    const oversize1 = syncWasmProjectConfig(projOversized, undefined, customInst);
    assert.equal(oversize1.loadedEntries, 0, "First oversized sync must report loadedEntries: 0");
    assert.ok(oversize1.warning && oversize1.warning.length > 0, "First oversized sync must emit a warning");
    assert.equal(
      diagnoseLeanSourceWasm(ringMarkerSrc, 0, customInst).some((d) => d.operator === "custom_ring_tac"),
      false,
      "Oversized sync failure must fail closed and clear prior custom tactics",
    );

    const oversize2 = syncWasmProjectConfig(projOversized, undefined, customInst);
    assert.equal(oversize2.loadedEntries, 0, "Repeated oversized sync must still report loadedEntries: 0 (no cache poisoning)");
    assert.ok(oversize2.warning && oversize2.warning.length > 0, "Repeated oversized sync must still emit a warning");

    const recovered = syncWasmProjectConfig(projWithCfg, undefined, customInst);
    assert.ok(recovered.loadedEntries >= baselineCount + 1, "Switching back to valid config must reload entries");
    assert.ok(
      diagnoseLeanSourceWasm(ringMarkerSrc, 0, customInst).some((d) => d.operator === "custom_ring_tac"),
      "Switching back to valid config must restore custom_ring_tac",
    );

    // 6. Mock instance missing lean_analyzer_load_resources_json must also report 0 on repeated calls
    const mockInst = { exports: { lean_analyzer_get_loaded_resource_count: () => 37 } };
    const mock1 = syncWasmProjectConfig(projWithCfg, undefined, mockInst);
    const mock2 = syncWasmProjectConfig(projWithCfg, undefined, mockInst);
    assert.equal(mock1.loadedEntries, 0);
    assert.equal(mock2.loadedEntries, 0);
    assert.ok(mock1.warning && mock2.warning);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
  console.log("  [PASS] WASM Resource Bundle Loading & Config Sync (lean_analyzer_load_resources_json)");
}

console.log("All Real Lean WASM Engine Integration tests passed 100% cleanly!");



