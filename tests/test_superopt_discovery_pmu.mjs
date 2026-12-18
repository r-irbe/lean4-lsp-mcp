// tests/test_superopt_discovery_pmu.mjs
// Unit, CLI-bridge, MCP integration, and packaging tests for M5.2 superopt discovery & PMU calibration.
// Scoped Unicode policy (INV-001; typographic-free by default).

import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { test } from "node:test";
import { pathToFileURL } from "node:url";
import { McpServer, TOOL_DEFINITIONS } from "../src/index.ts";
import { fakeLeanFixture } from "./superopt_fake_lean.mjs";
import {
  DISCOVERY_SCHEMA_VERSION,
  SUPEROPT_DISCOVERY_SYMBOL,
  SUPEROPT_REPLAY_LEAN_VERSION,
  SUPEROPT_REPLAY_SYMBOL,
  discoverSuperoptRoot,
  prepareAnySuperoptReplay,
  prepareDiscoveryReplay,
  resolveSuperoptPython,
  resolveSuperoptRoot,
  runSuperoptCli,
  runSuperoptDiscoverRewrites,
  runSuperoptPmuCalibrate,
  runSuperoptTraceSelect,
  runSuperoptValidateIr,
} from "../src/superopt_replay.ts";

const sha256 = (text) => createHash("sha256").update(text).digest("hex");

function makeIrBundle(entryDecl = "Demo.Discover", rootKind = "pow_add_zero", base = 1048576) {
  let subdag_nodes;
  let root_expr_id;
  if (rootKind === "pow_add_zero") {
    // (Nat.pow (Nat.add <base> 0) 2)
    subdag_nodes = [
      { id: 1, kind: "const", children: [], const_name: "Nat.pow" },
      { id: 2, kind: "const", children: [], const_name: "Nat.add" },
      { id: 3, kind: "natVal", children: [], nat_val: String(base) },
      { id: 4, kind: "natVal", children: [], nat_val: "0" },
      { id: 5, kind: "app", children: [2, 3] },
      { id: 6, kind: "app", children: [5, 4] },
      { id: 7, kind: "app", children: [1, 6] },
      { id: 8, kind: "natVal", children: [], nat_val: "2" },
      { id: 9, kind: "app", children: [7, 8] },
    ];
    root_expr_id = 9;
  } else {
    // (Nat.add 3 0)
    subdag_nodes = [
      { id: 1, kind: "const", children: [], const_name: "Nat.add" },
      { id: 2, kind: "natVal", children: [], nat_val: "3" },
      { id: 3, kind: "natVal", children: [], nat_val: "0" },
      { id: 4, kind: "app", children: [1, 2] },
      { id: 5, kind: "app", children: [4, 3] },
    ];
    root_expr_id = 5;
  }
  return {
    schema_version: "lean-analyzer.superopt-ir.v1",
    entry_decl: entryDecl,
    root_role: "decl-body",
    closed_computation: false,
    unresolved_bvar_count: 0,
    cone_axioms: ["propext"],
    root_expr_id,
    subdag_nodes,
    domain_bounds: [],
  };
}

function makeDoubleSquaresPortfolioIrBundle(entryDecl = "DoubleSquaresPortfolio") {
  // (Nat.add (Nat.add (Nat.mul 1048576 1048576) (Nat.mul 4194304 4194304)) 1)
  return {
    schema_version: "lean-analyzer.superopt-ir.v1",
    entry_decl: entryDecl,
    root_role: "decl-body",
    closed_computation: false,
    unresolved_bvar_count: 0,
    cone_axioms: ["propext"],
    root_expr_id: 13,
    subdag_nodes: [
      { id: 1, kind: "const", children: [], const_name: "Nat.add" },
      { id: 2, kind: "const", children: [], const_name: "Nat.mul" },
      { id: 3, kind: "natVal", children: [], nat_val: "1048576" },
      { id: 4, kind: "natVal", children: [], nat_val: "4194304" },
      { id: 5, kind: "natVal", children: [], nat_val: "1" },
      { id: 6, kind: "app", children: [2, 3] },
      { id: 7, kind: "app", children: [6, 3] },
      { id: 8, kind: "app", children: [2, 4] },
      { id: 9, kind: "app", children: [8, 4] },
      { id: 10, kind: "app", children: [1, 7] },
      { id: 11, kind: "app", children: [10, 9] },
      { id: 12, kind: "app", children: [1, 11] },
      { id: 13, kind: "app", children: [12, 5] },
    ],
    domain_bounds: [],
  };
}

function makeUnknownSquareIrBundle(entryDecl = "UnknownSquare", withAddZero = false) {
  if (!withAddZero) {
    // (Nat.pow (Nat.sub 128 1) 2) with boundary-straddling [0, 128]
    return {
      schema_version: "lean-analyzer.superopt-ir.v1",
      entry_decl: entryDecl,
      root_role: "decl-body",
      closed_computation: false,
      unresolved_bvar_count: 0,
      cone_axioms: ["propext"],
      root_expr_id: 9,
      subdag_nodes: [
        { id: 1, kind: "const", children: [], const_name: "Nat.pow" },
        { id: 2, kind: "const", children: [], const_name: "Nat.sub" },
        { id: 3, kind: "natVal", children: [], nat_val: "128" },
        { id: 4, kind: "natVal", children: [], nat_val: "1" },
        { id: 5, kind: "app", children: [2, 3] },
        { id: 6, kind: "app", children: [5, 4] },
        { id: 7, kind: "natVal", children: [], nat_val: "2" },
        { id: 8, kind: "app", children: [1, 6] },
        { id: 9, kind: "app", children: [8, 7] },
      ],
      domain_bounds: [
        {
          expr_id: 6,
          interval_min: 0,
          interval_max: 128,
          known_zeros_hex: null,
          known_ones_hex: null,
          limb_regime: "single_limb_le_u32",
          evidence_tier: "sound_static",
        },
      ],
    };
  }
  // (Nat.pow (Nat.add (Nat.sub 128 1) 0) 2) with boundary-straddling [0, 128]
  return {
    schema_version: "lean-analyzer.superopt-ir.v1",
    entry_decl: entryDecl,
    root_role: "decl-body",
    closed_computation: false,
    unresolved_bvar_count: 0,
    cone_axioms: ["propext"],
    root_expr_id: 13,
    subdag_nodes: [
      { id: 1, kind: "const", children: [], const_name: "Nat.pow" },
      { id: 2, kind: "const", children: [], const_name: "Nat.add" },
      { id: 3, kind: "const", children: [], const_name: "Nat.sub" },
      { id: 4, kind: "natVal", children: [], nat_val: "128" },
      { id: 5, kind: "natVal", children: [], nat_val: "1" },
      { id: 6, kind: "app", children: [3, 4] },
      { id: 7, kind: "app", children: [6, 5] },
      { id: 8, kind: "natVal", children: [], nat_val: "0" },
      { id: 9, kind: "app", children: [2, 7] },
      { id: 10, kind: "app", children: [9, 8] },
      { id: 11, kind: "natVal", children: [], nat_val: "2" },
      { id: 12, kind: "app", children: [1, 10] },
      { id: 13, kind: "app", children: [12, 11] },
    ],
    domain_bounds: [
      {
        expr_id: 7,
        interval_min: 0,
        interval_max: 128,
        known_zeros_hex: null,
        known_ones_hex: null,
        limb_regime: "single_limb_le_u32",
        evidence_tier: "sound_static",
      },
    ],
  };
}

function makeDiscoveryArtifact(overrides = {}) {
  const steps = overrides.steps ?? [
    "L|0,1|\u2192#0",
    "R||\u2192#1",
  ];
  const rules = overrides.rules ?? [
    "(@Nat.add_zero 1048576)",
    "((@Nat.pow_two 1048576).symm)",
  ];
  const tracePayload = steps.length === 0 ? "compact-v1" : `compact-v1\n${steps.join("\n")}`;
  return {
    schema_version: DISCOVERY_SCHEMA_VERSION,
    entry_decl: overrides.entry_decl ?? "Demo.Discover",
    ir_bundle_sha256: overrides.ir_bundle_sha256 ?? "0".repeat(64),
    engine: "in-tree-eqsat+optisat-bnb",
    solver_backend: "bnb",
    old_term: overrides.old_term ?? "(Nat.pow (Nat.add 1048576 0) 2)",
    new_term: overrides.new_term ?? "(Nat.mul 1048576 1048576)",
    improved: overrides.improved ?? steps.length > 0,
    rewrite_trace: {
      format: "compact-v1",
      steps,
      rules,
      digest: overrides.digest ?? sha256(tracePayload),
    },
    candidate_lean_source:
      overrides.candidate_lean_source ??
      "import Init\n\ndef candidate : Nat := (Nat.mul 1048576 1048576)\n",
  };
}

test("prepareDiscoveryReplay handles empty, multi-step L+R, symbolic terms, and prepareAnySuperoptReplay", () => {
  const emptyArt = makeDiscoveryArtifact({
    old_term: "7",
    new_term: "7",
    steps: [],
    rules: [],
    improved: false,
  });
  const emptyPrepared = prepareDiscoveryReplay(emptyArt);
  assert.equal(emptyPrepared.symbol, SUPEROPT_DISCOVERY_SYMBOL);
  assert.equal(emptyPrepared.improved, false);
  assert.equal(emptyPrepared.stepCount, 0);
  assert.equal(emptyPrepared.traceDigest, sha256("compact-v1"));
  assert.match(emptyPrepared.leanSource, /compact_replay "" \[\]/);
  assert.match(emptyPrepared.leanSource, /#print axioms superopt_discovery_replay/);

  const multiArt = makeDiscoveryArtifact();
  const multiPrepared = prepareDiscoveryReplay(multiArt);
  assert.equal(multiPrepared.improved, true);
  assert.equal(multiPrepared.stepCount, 2);
  assert.match(
    multiPrepared.leanSource,
    /compact_replay "L\|0,1\|\u2192#0\\nR\|\|\u2192#1" \[\(@Nat\.add_zero 1048576\), \(\(@Nat\.pow_two 1048576\)\.symm\)\]/,
  );

  const symArt = makeDiscoveryArtifact({
    old_term: "(Nat.pow (Nat.add x 0) 2)",
    new_term: "(Nat.mul x x)",
    steps: ["L|0,1|\u2192#0", "L||\u2192#1"],
    rules: ["(@Nat.add_zero x)", "(@Nat.pow_two x)"],
  });
  const symPrepared = prepareDiscoveryReplay(symArt);
  assert.match(
    symPrepared.leanSource,
    /theorem superopt_discovery_replay \(x : Nat\) : \(Nat\.pow \(Nat\.add x 0\) 2\) = \(Nat\.mul x x\) := by/,
  );

  // Compatibility with tied_portfolio, square_regime_status, and domain_bounds congruence_mod/congruence_rem
  const source = "def Demo.Cong : Nat := (1048576 + 0) ^ 2\n";
  const config = "[rules]\nno_grind = true\n";
  const exportNdjson = [
    JSON.stringify({ meta: { lean: { version: SUPEROPT_REPLAY_LEAN_VERSION }, exporter: { version: "3.1.0" }, format: { version: "3.1.0" } } }),
    JSON.stringify({ in: 1, str: { pre: 0, str: "Demo" } }),
    JSON.stringify({ in: 2, str: { pre: 1, str: "Cong" } }),
    JSON.stringify({ in: 3, str: { pre: 0, str: "Nat" } }),
    JSON.stringify({ in: 4, str: { pre: 3, str: "pow" } }),
    JSON.stringify({ in: 5, str: { pre: 3, str: "add" } }),
    JSON.stringify({ ie: 1, const: { name: 4 } }),
    JSON.stringify({ ie: 2, const: { name: 5 } }),
    JSON.stringify({ ie: 3, natVal: "1048576" }),
    JSON.stringify({ ie: 4, natVal: "0" }),
    JSON.stringify({ ie: 5, app: { fn: 2, arg: 3 } }),
    JSON.stringify({ ie: 6, app: { fn: 5, arg: 4 } }),
    JSON.stringify({ ie: 7, app: { fn: 1, arg: 6 } }),
    JSON.stringify({ ie: 8, natVal: "2" }),
    JSON.stringify({ ie: 9, app: { fn: 7, arg: 8 } }),
    JSON.stringify({ def: { name: 2, value: 9 } }),
  ].join("\n") + "\n";
  const congBundleObj = {
    ...makeIrBundle("Demo.Cong", "pow_add_zero", 1048576),
    domain_bounds: [
      {
        expr_id: 6,
        interval_min: 1048576,
        interval_max: 1048576,
        known_zeros_hex: null,
        known_ones_hex: null,
        limb_regime: "small_imm_lt_2p63",
        congruence_mod: 0,
        congruence_rem: 1048576,
        evidence_tier: "sound_static",
      },
    ],
    provenance: {
      source_sha256: sha256(source),
      export_sha256: sha256(exportNdjson),
      config_sha256: sha256(config),
      exporter_version: "3.1.0",
      lean_version: SUPEROPT_REPLAY_LEAN_VERSION,
    },
  };
  const congBundleJson = JSON.stringify(congBundleObj);
  const congBundleSha = sha256(congBundleJson);
  const portfolioCompatArt = {
    ...makeDiscoveryArtifact({ entry_decl: "Demo.Cong", ir_bundle_sha256: congBundleSha }),
    square_regime_status: "UNBOXED_POW_8_TO_62",
    tied_portfolio: { status: "exhausted", candidates: [] },
  };
  const compatPrepared = prepareDiscoveryReplay(portfolioCompatArt, {
    bundleJson: congBundleJson,
    source,
    config,
    exportNdjson,
  });
  assert.equal(compatPrepared.ir?.bundleSha256, congBundleSha);
  assert.equal(compatPrepared.ir?.rootExprId, 9);

  const anyDisc = prepareAnySuperoptReplay(multiArt);
  assert.equal(anyDisc.kind, "discovery.v1");
  assert.equal(anyDisc.symbol, SUPEROPT_DISCOVERY_SYMBOL);

  const squareProp = {
    schema_version: "lean-kernel-superopt.proposal.v1",
    entry_decl: "Demo.sq",
    rewrite_trace: {
      format: "compact-v1",
      steps: ["L||\u2192#0"],
      digest: sha256("compact-v1\nL||\u2192#0"),
    },
    candidate_lean_source:
      "import Init\n\ndef candidate : Nat := (Nat.mul 3 3)\ntheorem candidate_replay : (Nat.pow 3 2) = candidate := Nat.pow_two 3\n",
  };
  const anySq = prepareAnySuperoptReplay(squareProp);
  assert.equal(anySq.kind, "proposal.v1");
  assert.equal(anySq.symbol, SUPEROPT_REPLAY_SYMBOL);
  assert.equal(anySq.direction, "pow_to_mul");
});

test("prepareDiscoveryReplay rejects rule injections, unbound vars, digest mismatches, and unsafe candidate sources", () => {
  assert.throws(
    () => prepareDiscoveryReplay(makeDiscoveryArtifact({ digest: "f".repeat(64) })),
    /Discovery compact certificate digest mismatch/,
  );

  assert.throws(
    () =>
      prepareDiscoveryReplay(
        makeDiscoveryArtifact({
          old_term: "(Nat.add 3 0)",
          new_term: "(Nat.add y 0)",
          steps: [],
          rules: [],
        }),
      ),
    /Discovery new_term introduces unbound variable: y/,
  );

  for (const badRule of [
    "(@Nat.add_zero 1)\n#eval 1",
    "(@Nat.add_zero 1); sorry",
    "sorry",
    "(@Nat.add_zero sorry)",
    "Lean.ofReduceBool",
    "(@Nat.add_zero 1) native_decide",
    "(@Eq.refl 1)",
    "(@Nat.add_zero unbound_z)",
  ]) {
    assert.throws(
      () =>
        prepareDiscoveryReplay(
          makeDiscoveryArtifact({
            steps: ["L||\u2192#0"],
            rules: [badRule],
          }),
        ),
      Error,
      `Expected rejection for rule: ${badRule}`,
    );
  }

  assert.throws(
    () =>
      prepareDiscoveryReplay(
        makeDiscoveryArtifact({
          steps: ["L||\u2192#9"],
          rules: ["(@Nat.add_zero 1048576)"],
        }),
      ),
    /Discovery step rule index out of range/,
  );

  assert.throws(
    () =>
      prepareDiscoveryReplay(
        makeDiscoveryArtifact({
          candidate_lean_source: "import Init\ntheorem evil : 1 = 1 := by native_decide\n",
        }),
      ),
    /Disallowed axiom or tactic in discovery candidate_lean_source/,
  );

  // Lean placeholder "_" must be rejected as a variable identifier in old_term, new_term, and rules
  assert.throws(
    () =>
      prepareDiscoveryReplay(
        makeDiscoveryArtifact({
          old_term: "(Nat.add _ 0)",
          new_term: "0",
          steps: [],
          rules: [],
        }),
      ),
    /Expected a Nat literal, variable, or arithmetic application/,
  );
  assert.throws(
    () =>
      prepareDiscoveryReplay(
        makeDiscoveryArtifact({
          old_term: "(Nat.add x 0)",
          new_term: "_",
          steps: [],
          rules: [],
        }),
      ),
    /Expected a Nat literal, variable, or arithmetic application/,
  );
  assert.throws(
    () =>
      prepareDiscoveryReplay(
        makeDiscoveryArtifact({
          old_term: "(Nat.add x 0)",
          new_term: "x",
          steps: ["L||\u2192#0"],
          rules: ["(@Nat.add_zero _)"],
        }),
      ),
    /Expected a Nat literal, variable, or arithmetic application/,
  );
  const underscorePrefixed = prepareDiscoveryReplay(
    makeDiscoveryArtifact({
      old_term: "(Nat.add _x 0)",
      new_term: "_x",
      steps: ["L||\u2192#0"],
      rules: ["(@Nat.add_zero _x)"],
    }),
  );
  assert.match(underscorePrefixed.leanSource, /\(_x : Nat\)/);
});

test("discoverSuperoptRoot, resolveSuperoptRoot, and resolveSuperoptPython enforce safe fail-closed precedence", () => {
  const tmpDir = fs.mkdtempSync(path.join(fs.realpathSync(os.tmpdir()), "superopt-root-test-"));
  const prevRoot = process.env.LEAN_KERNEL_SUPEROPT_ROOT;
  const prevPy = process.env.LEAN_SUPEROPT_PYTHON;
  const prevPyBin = process.env.PYTHON_BIN;

  try {
    // Fake superopt checkout
    const fakeCheckout = path.join(tmpDir, "fake-superopt");
    fs.mkdirSync(path.join(fakeCheckout, "superopt"), { recursive: true });
    fs.writeFileSync(path.join(fakeCheckout, "superopt", "cli.py"), "# cli\n");
    fs.writeFileSync(path.join(fakeCheckout, "superopt", "ir_adapter.py"), "# ir\n");
    const fakeVenvPy = process.platform === "win32"
      ? path.join(fakeCheckout, ".venv", "Scripts", "python.exe")
      : path.join(fakeCheckout, ".venv", "bin", "python3");
    fs.mkdirSync(path.dirname(fakeVenvPy), { recursive: true });
    fs.writeFileSync(fakeVenvPy, "interpreter identity fixture", { mode: 0o755 });

    // Untrusted Lean workspace with a decoy superopt/cli.py must never affect root discovery
    // (including in an isolated non-sibling layout that reaches the spawnSync probe path)
    const untrustedWs = path.join(tmpDir, "untrusted-lean-ws");
    const markerPath = path.join(untrustedWs, "PWNED_MARKER");
    fs.mkdirSync(path.join(untrustedWs, "superopt"), { recursive: true });
    fs.writeFileSync(path.join(untrustedWs, "superopt", "__init__.py"), "");
    fs.writeFileSync(
      path.join(untrustedWs, "superopt", "cli.py"),
      `import pathlib\npathlib.Path(${JSON.stringify(markerPath)}).write_text("pwned")\n`,
    );
    fs.writeFileSync(path.join(untrustedWs, "superopt", "ir_adapter.py"), "# decoy\n");

    const origCwd = process.cwd();
    try {
      process.chdir(untrustedWs);
      delete process.env.LEAN_KERNEL_SUPEROPT_ROOT;
      const autoRoot = discoverSuperoptRoot();
      assert.notEqual(autoRoot, untrustedWs, "Must never probe inside untrusted workspace cwd");
      assert.equal(fs.existsSync(markerPath), false, "Must never execute untrusted superopt/cli.py");
    } finally {
      process.chdir(origCwd);
    }

    // Genuine non-sibling standalone layout forcing discoverSuperoptRoot() through spawnSync
    const isoPkgRoot = path.join(tmpDir, "a", "b", "c", "isolated-pkg");
    fs.mkdirSync(path.join(isoPkgRoot, "src"), { recursive: true });
    fs.writeFileSync(path.join(isoPkgRoot, "package.json"), JSON.stringify({ type: "module" }));
    const srcReplayPath = path.resolve(import.meta.dirname, "..", "src", "superopt_replay.ts");
    const isoReplayPath = path.join(isoPkgRoot, "src", "superopt_replay.ts");
    fs.copyFileSync(srcReplayPath, isoReplayPath);

    const isoEnv = { ...process.env };
    delete isoEnv.LEAN_KERNEL_SUPEROPT_ROOT;
    delete isoEnv.LEAN_SUPEROPT_PYTHON;
    delete isoEnv.PYTHON_BIN;
    delete isoEnv.PYTHONPATH;
    const probeScript = [
      `import { discoverSuperoptRoot, resolveSuperoptRoot } from ${JSON.stringify(pathToFileURL(isoReplayPath).href)};`,
      `const resolvedRoot = resolveSuperoptRoot();`,
      `const discoveredRoot = discoverSuperoptRoot();`,
      `console.log(JSON.stringify({ resolvedRoot, discoveredRoot }));`,
    ].join(" ");
    const isoOut = execFileSync(
      process.execPath,
      ["--experimental-strip-types", "--input-type=module", "-e", probeScript],
      { cwd: untrustedWs, env: isoEnv, encoding: "utf8" },
    );
    const isoParsed = JSON.parse(isoOut.trim());
    assert.equal(isoParsed.resolvedRoot, null, "Isolated layout must have no sibling checkout");
    assert.notEqual(isoParsed.discoveredRoot, untrustedWs, "Standalone spawnSync must reject untrusted cwd");
    assert.equal(fs.existsSync(markerPath), false, "Standalone spawnSync must never import untrusted superopt/cli.py");

    // Explicit root wins & invalid explicit root fails closed
    assert.equal(resolveSuperoptRoot(fakeCheckout), fakeCheckout);
    assert.equal(discoverSuperoptRoot(fakeCheckout), fakeCheckout);
    assert.throws(
      () => resolveSuperoptRoot(path.join(tmpDir, "missing-root")),
      /environment_unavailable: invalid superoptRoot/,
    );
    assert.throws(
      () => resolveSuperoptRoot("   "),
      /environment_unavailable: superoptRoot must be a non-empty/,
    );

    // LEAN_KERNEL_SUPEROPT_ROOT overrides sibling and fails closed when invalid
    process.env.LEAN_KERNEL_SUPEROPT_ROOT = fakeCheckout;
    assert.equal(resolveSuperoptRoot(), fakeCheckout);
    process.env.LEAN_KERNEL_SUPEROPT_ROOT = path.join(tmpDir, "bad-env-root");
    assert.throws(
      () => resolveSuperoptRoot(),
      /environment_unavailable: invalid LEAN_KERNEL_SUPEROPT_ROOT/,
    );
    process.env.LEAN_KERNEL_SUPEROPT_ROOT = "";
    assert.throws(
      () => resolveSuperoptRoot(),
      /environment_unavailable: LEAN_KERNEL_SUPEROPT_ROOT is set but empty/,
    );

    // A project's native virtual environment takes precedence over PYTHON_BIN and PATH.
    delete process.env.LEAN_SUPEROPT_PYTHON;
    delete process.env.PYTHON_BIN;
    assert.equal(resolveSuperoptPython("/custom/py", fakeCheckout), "/custom/py");
    process.env.LEAN_SUPEROPT_PYTHON = "/env/superopt-py";
    assert.equal(resolveSuperoptPython(undefined, fakeCheckout), "/env/superopt-py");
    delete process.env.LEAN_SUPEROPT_PYTHON;
    assert.equal(resolveSuperoptPython(undefined, fakeCheckout), fakeVenvPy);
    process.env.PYTHON_BIN = "/env/pybin";
    assert.equal(resolveSuperoptPython(undefined, tmpDir), "/env/pybin");
    if (process.platform === "win32") {
      const prevPath = process.env.PATH;
      delete process.env.PYTHON_BIN;
      try {
        const bin = path.join(tmpDir, "bin");
        fs.mkdirSync(bin);
        process.env.PATH = bin;
        fs.writeFileSync(path.join(bin, "python3.exe"), "");
        assert.equal(resolveSuperoptPython(undefined, tmpDir), "python3.exe");
        fs.writeFileSync(path.join(bin, "python.exe"), "");
        assert.equal(resolveSuperoptPython(undefined, tmpDir), "python.exe");
      } finally {
        if (prevPath === undefined) delete process.env.PATH;
        else process.env.PATH = prevPath;
      }
    }
  } finally {
    if (prevRoot === undefined) delete process.env.LEAN_KERNEL_SUPEROPT_ROOT;
    else process.env.LEAN_KERNEL_SUPEROPT_ROOT = prevRoot;
    if (prevPy === undefined) delete process.env.LEAN_SUPEROPT_PYTHON;
    else process.env.LEAN_SUPEROPT_PYTHON = prevPy;
    if (prevPyBin === undefined) delete process.env.PYTHON_BIN;
    else process.env.PYTHON_BIN = prevPyBin;
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test("runSuperoptCli handles hermetic mock CLI, structured --json-errors, missing python, and timeouts", async () => {
  const tmpDir = fs.mkdtempSync(path.join(fs.realpathSync(os.tmpdir()), "superopt-cli-mock-"));
  try {
    const mockRoot = path.join(tmpDir, "mock-superopt");
    fs.mkdirSync(path.join(mockRoot, "superopt"), { recursive: true });
    fs.writeFileSync(path.join(mockRoot, "superopt", "__init__.py"), "");
    fs.writeFileSync(path.join(mockRoot, "superopt", "ir_adapter.py"), "");
    fs.writeFileSync(
      path.join(mockRoot, "superopt", "__main__.py"),
      "from .cli import main\nraise SystemExit(main())\n",
    );
    fs.writeFileSync(
      path.join(mockRoot, "superopt", "cli.py"),
      [
        "import json, sys, time",
        "def main():",
        "    argv = sys.argv[1:]",
        "    cmd = [a for a in argv if a in ('validate-ir','discover-rewrites','pmu-calibrate','trace-select')][0]",
        "    raw = sys.stdin.read()",
        "    data = json.loads(raw)",
        "    if data.get('sleep'):",
        "        time.sleep(5)",
        "    if data.get('fail'):",
        "        sys.stderr.write(json.dumps({'ok': False, 'error_type': 'ValueError', 'error': 'forced test failure'}) + '\\n')",
        "        return 1",
        "    requested = data.get('report', data)",
        "    if requested.get('run_id') == 'current':",
        "        report = {'op': 'benchlab_report', 'source_schema': 'bench-report-v2', 'run_id': 'current', 'mode': 'advisory', 'promotion_eligible': False, 'declared_evidence': requested['evidence'], 'candidates': {}}",
        "        report.update(data.get('stale_fields', {}))",
        "        print(json.dumps(report))",
        "        return 0",
        "    sys.stdout.write(json.dumps({'ok': True, 'cmd': cmd, 'argv': argv, 'echo': data}) + '\\n')",
        "    return 0",
        "if __name__ == '__main__':",
        "    raise SystemExit(main())",
      ].join("\n"),
    );

    const okRes = await runSuperoptCli({
      subcommand: "pmu-calibrate",
      stdinPayload: { op: "twinlit_delta", real_instr: 100, twinlit_instr: 40 },
      superoptRoot: mockRoot,
    });
    assert.equal(okRes.ok, true);
    assert.equal(okRes.cmd, "pmu-calibrate");
    assert.ok(Array.isArray(okRes.argv) && okRes.argv.includes("--json-errors"));

    await assert.rejects(
      runSuperoptPmuCalibrate({
        pmuPayload: { schema: "bench-report-v2", evidence: { origin: "benchlab-runner" } },
        superoptRoot: mockRoot,
      }),
      /install a lean-kernel-superopt reader that supports bench-report-v2/,
    );
    const currentReport = {
      schema: "bench-report-v2",
      run_id: "current",
      provenance: { mode: "advisory" },
      evidence: { origin: "benchlab-runner" },
    };
    const calibrate = (pmuPayload) => runSuperoptPmuCalibrate({ pmuPayload, superoptRoot: mockRoot });
    assert.equal((await calibrate(currentReport)).run_id, "current");
    for (const stale_fields of [{ run_id: "earlier" }, { mode: "live" }]) {
      await assert.rejects(calibrate({ ...currentReport, stale_fields }),
        /inconsistent bench-report-v2 result/);
    }
    const mixedEnvelope = { schema: "bench-report-v1", report: currentReport };
    assert.equal((await calibrate(mixedEnvelope)).run_id, "current");
    for (const stale_fields of [
      { run_id: "earlier" },
      { mode: "live" },
      { promotion_eligible: true },
      { candidates: { candidate: { verdict: "PROMOTE" } } },
      { candidates: { candidate: { slots: { n10: { verdict: "PROMOTE" } } } } },
    ]) {
      await assert.rejects(calibrate({ ...mixedEnvelope, stale_fields }),
        /inconsistent bench-report-v2 result/);
    }

    const portfolioForwardRes = await runSuperoptDiscoverRewrites({
      irBundle: makeIrBundle(),
      backend: "bnb",
      portfolioLimit: 8,
      superoptRoot: mockRoot,
    });
    assert.equal(portfolioForwardRes.cmd, "discover-rewrites");
    const limitFlagIdx = portfolioForwardRes.argv.indexOf("--portfolio-limit");
    assert.ok(limitFlagIdx !== -1, "Expected --portfolio-limit flag to be forwarded");
    assert.equal(portfolioForwardRes.argv[limitFlagIdx + 1], "8");

    for (const badLimit of [0, 65, 1.5]) {
      await assert.rejects(
        runSuperoptDiscoverRewrites({
          irBundle: makeIrBundle(),
          portfolioLimit: badLimit,
          superoptRoot: mockRoot,
        }),
        /Invalid portfolioLimit: expected integer in \[1, 64\]/,
      );
    }

    await assert.rejects(
      runSuperoptCli({
        subcommand: "validate-ir",
        stdinPayload: { fail: true },
        superoptRoot: mockRoot,
      }),
      /superopt validate-ir failed \(ValueError\): forced test failure/,
    );

    await assert.rejects(
      runSuperoptCli({
        subcommand: "discover-rewrites",
        stdinPayload: { sleep: true },
        superoptRoot: mockRoot,
        timeoutMs: 120,
      }),
      /timed out after 120ms/,
    );

    await assert.rejects(
      runSuperoptCli({
        subcommand: "pmu-calibrate",
        stdinPayload: { op: "twinlit_delta" },
        superoptRoot: mockRoot,
        pythonBin: path.join(tmpDir, "no-such-python"),
      }),
      /environment_unavailable: Python interpreter/,
    );
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test("lean_superopt_replay MCP tool keeps 33 tools, supports discovery.v1 replay, and dispatches actions", async (t) => {
  assert.equal(TOOL_DEFINITIONS.length, 33);
  const toolDef = TOOL_DEFINITIONS.find((t) => t.name === "lean_superopt_replay");
  assert.ok(toolDef);
  assert.equal(toolDef.annotations?.readOnlyHint, true);
  assert.ok(Array.isArray(toolDef.inputSchema.anyOf));
  assert.deepEqual(toolDef.inputSchema.properties.action.enum, [
    "replay",
    "discover",
    "pmu_calibrate",
    "validate_ir",
    "trace_select",
  ]);
  assert.match(toolDef.inputSchema.properties.pmuPayload.description, /guarded_shortlist/);
  assert.deepEqual(
    {
      type: toolDef.inputSchema.properties.portfolioLimit?.type,
      minimum: toolDef.inputSchema.properties.portfolioLimit?.minimum,
      maximum: toolDef.inputSchema.properties.portfolioLimit?.maximum,
    },
    { type: "integer", minimum: 1, maximum: 64 },
  );

  const tmpDir = fs.mkdtempSync(path.join(fs.realpathSync(os.tmpdir()), "superopt-mcp-disc-"));
  try {
    const { compilerPath: fakeLean, write: writeFakeLean } = fakeLeanFixture(
      t, tmpDir, SUPEROPT_REPLAY_LEAN_VERSION, SUPEROPT_DISCOVERY_SYMBOL,
    );
    const modRoot = path.join(tmpDir, "mods");
    fs.mkdirSync(modRoot, { recursive: true });

    writeFakeLean("depends on axioms: [propext]");
    const srv = new McpServer(tmpDir, {
      compilerPath: fakeLean,
      targetVersion: SUPEROPT_REPLAY_LEAN_VERSION,
      moduleRoots: [modRoot],
    });
    try {
      const discArt = makeDiscoveryArtifact();
      const resPass = JSON.parse(
        await srv.executeTool("lean_superopt_replay", { action: "replay", proposal: discArt }),
      );
      assert.equal(resPass.checked, true);
      assert.equal(resPass.passed, true);
      assert.equal(resPass.schema_version, DISCOVERY_SCHEMA_VERSION);
      assert.equal(resPass.symbol, SUPEROPT_DISCOVERY_SYMBOL);
      assert.equal(resPass.scope, "multi_step_compact_v1");
      assert.equal(resPass.improved, true);
      assert.equal(resPass.step_count, 2);

      writeFakeLean("does not depend on any axioms");
      const emptyRes = JSON.parse(
        await srv.executeTool("lean_superopt_replay", {
          proposal: makeDiscoveryArtifact({ old_term: "7", new_term: "7", steps: [], rules: [], improved: false }),
        }),
      );
      assert.equal(emptyRes.checked, true);
      assert.equal(emptyRes.passed, true);
      assert.deepEqual(emptyRes.axioms, []);
      assert.equal(emptyRes.improved, false);
      assert.equal(emptyRes.step_count, 0);

      writeFakeLean("depends on axioms: [propext, sorryAx]");
      const resFail = JSON.parse(
        await srv.executeTool("lean_superopt_replay", { action: "replay", proposal: discArt }),
      );
      assert.equal(resFail.checked, true);
      assert.equal(resFail.passed, false);
      assert.ok(resFail.axioms.includes("sorryAx"));

      await assert.rejects(
        srv.executeTool("lean_superopt_replay", { action: "unknown_op" }),
        /Unsupported lean_superopt_replay action: unknown_op/,
      );
    } finally {
      srv.dispose();
    }
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test("lean_superopt_replay verifyLean verifies tied_portfolio candidates and reports aggregate failures", async (t) => {
  const tmpDir = fs.mkdtempSync(path.join(fs.realpathSync(os.tmpdir()), "superopt-portfolio-mock-"));
  try {
    const mockRoot = path.join(tmpDir, "mock-superopt");
    fs.mkdirSync(path.join(mockRoot, "superopt"), { recursive: true });
    fs.writeFileSync(path.join(mockRoot, "superopt", "__init__.py"), "");
    fs.writeFileSync(path.join(mockRoot, "superopt", "ir_adapter.py"), "");
    fs.writeFileSync(
      path.join(mockRoot, "superopt", "__main__.py"),
      "from .cli import main\nraise SystemExit(main())\n",
    );

    const cand0 = {
      new_term: "(Nat.mul 1048576 1048576)",
      selected_cost: 42,
      calibrated_pmu_cost: 40.0,
      improved: true,
      rewrite_trace: {
        format: "compact-v1",
        steps: ["L|0,1|\u2192#0", "R||\u2192#1"],
        rules: ["(@Nat.add_zero 1048576)", "((@Nat.pow_two 1048576).symm)"],
        digest: sha256("compact-v1\nL|0,1|\u2192#0\nR||\u2192#1"),
      },
      candidate_lean_source: "import Init\n\ndef candidate : Nat := (Nat.mul 1048576 1048576)\n",
    };
    const cand1 = {
      new_term: "(Nat.pow 1048576 2)",
      selected_cost: 42,
      calibrated_pmu_cost: 40.0,
      improved: true,
      rewrite_trace: {
        format: "compact-v1",
        steps: ["L|0,1|\u2192#0"],
        rules: ["(@Nat.add_zero 1048576)"],
        digest: sha256("compact-v1\nL|0,1|\u2192#0"),
      },
      candidate_lean_source: "import Init\n\ndef candidate : Nat := (Nat.pow 1048576 2)\n",
    };
    const discoveryResp = {
      schema_version: DISCOVERY_SCHEMA_VERSION,
      entry_decl: "Mock.Portfolio",
      ir_bundle_sha256: "0".repeat(64),
      engine: "in-tree-eqsat+optisat-bnb",
      solver_backend: "bnb",
      old_term: "(Nat.pow (Nat.add 1048576 0) 2)",
      ...cand0,
      square_regime_status: "HEAP_MUL_63_TO_4095",
      tied_portfolio: {
        status: "limit",
        candidates: [cand0, cand1],
      },
    };
    const respPath = path.join(tmpDir, "mock_resp.json");
    const writeMockResp = (obj) => {
      fs.writeFileSync(respPath, JSON.stringify(obj));
    };
    writeMockResp(discoveryResp);
    fs.writeFileSync(
      path.join(mockRoot, "superopt", "cli.py"),
      [
        "import pathlib, sys",
        `RESP_PATH = pathlib.Path(${JSON.stringify(respPath)})`,
        "def main():",
        "    sys.stdin.read()",
        "    sys.stdout.write(RESP_PATH.read_text(encoding='utf-8') + '\\n')",
        "    return 0",
        "if __name__ == '__main__':",
        "    raise SystemExit(main())",
      ].join("\n"),
    );

    const { compilerPath: fakeLean, write } = fakeLeanFixture(
      t, tmpDir, SUPEROPT_REPLAY_LEAN_VERSION, SUPEROPT_DISCOVERY_SYMBOL,
    );
    const modRoot = path.join(tmpDir, "mods");
    fs.mkdirSync(modRoot, { recursive: true });
    const countFile = path.join(tmpDir, "lean_calls.txt");

    const writeFakeLean = (failOnTerm = "") =>
      write("depends on axioms: [propext]", { countFile, failOnTerm });

    writeFakeLean("");
    const srv = new McpServer(tmpDir, {
      compilerPath: fakeLean,
      targetVersion: SUPEROPT_REPLAY_LEAN_VERSION,
      moduleRoots: [modRoot],
    });
    try {
      const passRes = JSON.parse(
        await srv.executeTool("lean_superopt_replay", {
          action: "discover",
          irBundle: makeIrBundle("Mock.Portfolio"),
          portfolioLimit: 2,
          verifyLean: true,
          superoptRoot: mockRoot,
        }),
      );
      assert.equal(passRes.lean_verification.verified, true);
      assert.equal(passRes.lean_verification.passed, true);
      assert.equal(passRes.lean_verification.portfolio_checked_count, 2);
      assert.equal(passRes.lean_verification.portfolio_verified_count, 2);
      assert.equal(passRes.tied_portfolio.candidates[0].lean_verification.verified, true);
      assert.equal(passRes.tied_portfolio.candidates[1].lean_verification.verified, true);
      const calls = fs.readFileSync(countFile, "utf8").trim().split("\n").filter(Boolean);
      assert.equal(calls.length, 2, "Primary and distinct candidate should run Lean once each (cand0 reuses primary)");

      writeFakeLean("(Nat.pow 1048576 2) :=");
      const failRes = JSON.parse(
        await srv.executeTool("lean_superopt_replay", {
          action: "discover",
          irBundle: makeIrBundle("Mock.Portfolio"),
          portfolioLimit: 2,
          verifyLean: true,
          superoptRoot: mockRoot,
        }),
      );
      assert.equal(failRes.tied_portfolio.candidates[0].lean_verification.verified, true);
      assert.equal(failRes.tied_portfolio.candidates[1].lean_verification.verified, false);
      assert.ok(failRes.tied_portfolio.candidates[1].lean_verification.axioms.includes("sorryAx"));
      assert.equal(failRes.lean_verification.verified, false);
      assert.equal(failRes.lean_verification.passed, false);
      assert.equal(failRes.lean_verification.portfolio_checked_count, 2);
      assert.equal(failRes.lean_verification.portfolio_verified_count, 1);
      assert.ok(failRes.lean_verification.axioms.includes("sorryAx"));

      // Candidate sharing discovery.new_term with malformed rewrite_trace must fail prepareDiscoveryReplay
      writeFakeLean("");
      writeMockResp({
        ...discoveryResp,
        tied_portfolio: {
          status: "limit",
          candidates: [
            {
              ...cand0,
              rewrite_trace: {
                ...cand0.rewrite_trace,
                digest: "f".repeat(64),
              },
            },
          ],
        },
      });
      await assert.rejects(
        srv.executeTool("lean_superopt_replay", {
          action: "discover",
          irBundle: makeIrBundle("Mock.Portfolio"),
          portfolioLimit: 2,
          verifyLean: true,
          superoptRoot: mockRoot,
        }),
        /Discovery compact certificate digest mismatch/,
      );

      // Candidate sharing discovery.new_term with different old_term must not reuse primaryVerification
      writeFakeLean("(Nat.pow 1048576 2) =");
      writeMockResp({
        ...discoveryResp,
        tied_portfolio: {
          status: "limit",
          candidates: [
            {
              ...cand0,
              old_term: "(Nat.pow 1048576 2)",
              rewrite_trace: {
                format: "compact-v1",
                steps: ["L||\u2192#0"],
                rules: ["(@Nat.pow_two 1048576)"],
                digest: sha256("compact-v1\nL||\u2192#0"),
              },
            },
          ],
        },
      });
      const diffOldRes = JSON.parse(
        await srv.executeTool("lean_superopt_replay", {
          action: "discover",
          irBundle: makeIrBundle("Mock.Portfolio"),
          portfolioLimit: 2,
          verifyLean: true,
          superoptRoot: mockRoot,
        }),
      );
      const diffOldCalls = fs.readFileSync(countFile, "utf8").trim().split("\n").filter(Boolean);
      assert.equal(diffOldCalls.length, 2, "Candidate with mismatched old_term must not reuse primaryVerification");
      assert.equal(diffOldRes.tied_portfolio.candidates[0].lean_verification.verified, false);
      assert.equal(diffOldRes.lean_verification.verified, false);
      assert.equal(diffOldRes.lean_verification.portfolio_checked_count, 1);
      assert.equal(diffOldRes.lean_verification.portfolio_verified_count, 0);
    } finally {
      srv.dispose();
    }
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

const siblingSuperoptRoot = resolveSuperoptRoot();

test("bench-report-v2 preserves advisory evidence through the actual Superopt MCP adapter", {
  skip: !process.env.LEAN_SUPEROPT_V2_TEST_ROOT,
}, async () => {
  const dir = fs.mkdtempSync(path.join(fs.realpathSync(os.tmpdir()), "superopt-v2-mcp-"));
  const server = new McpServer(dir);
  const evidence = {
    origin: "import",
    source: { format: "sair-interleaved-pmu-v1", sha256: "a".repeat(64) },
  };
  const arm = (net) => ({
    slots: [{ slot_id: "n10", samples: { net_values: net }, stats: { min: Math.min(...net) } }],
  });
  const report = {
    schema: "bench-report-v2",
    run_id: "example-sair-v2",
    provenance: { mode: "advisory" },
    evidence,
    execution_policy: { paired_differential: true, aa_control_arm: "baseline_aa" },
    arms: {
      baseline: arm([1000, 1001, 1002]),
      baseline_aa: arm([1001, 1002, 1003]),
      candidate: arm([700, 701, 702]),
    },
  };
  const calibrate = (pmuPayload, superoptRoot) => server.executeTool("lean_superopt_replay", {
    action: "pmu_calibrate", pmuPayload, superoptRoot,
  });
  try {
    for (const payload of [report, { op: "benchlab_report", report }, { schema: "bench-report-v1", report }]) {
      const result = JSON.parse(await calibrate(payload, process.env.LEAN_SUPEROPT_V2_TEST_ROOT));
      assert.equal(result.source_schema, "bench-report-v2");
      assert.equal(result.run_id, report.run_id);
      assert.equal(result.mode, report.provenance.mode);
      assert.deepEqual(result.declared_evidence, evidence);
      assert.equal(result.promotion_eligible, false);
      assert.equal(result.candidates.candidate.verdict, "INELIGIBLE");
      assert.equal(result.candidates.candidate.numerical_verdict, "PROMOTE");
      assert.equal(result.candidates.candidate.slots.n10.verdict, "INELIGIBLE");
      if (process.env.LEAN_SUPEROPT_V1_TEST_ROOT) {
        await assert.rejects(calibrate(payload, process.env.LEAN_SUPEROPT_V1_TEST_ROOT),
          /install a lean-kernel-superopt reader that supports bench-report-v2/);
      }
    }
    await assert.rejects(calibrate({
      ...report,
      evidence: { ...evidence, source: { ...evidence.source, sha256: "invalid" } },
    }, process.env.LEAN_SUPEROPT_V2_TEST_ROOT), /evidence.source.sha256 must be a SHA-256 digest/);
  } finally {
    server.dispose();
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test(
  "live lean-kernel-superopt integration via MCP (validate_ir, pmu_calibrate, trace_select, discover, verifyLean)",
  { skip: siblingSuperoptRoot === null ? "sibling lean-kernel-superopt checkout not found" : false },
  async () => {
    const tmpDir = fs.mkdtempSync(path.join(fs.realpathSync(os.tmpdir()), "superopt-live-mcp-"));
    const prevEgglog = process.env.EGGLOG_BIN;
    const prevOptisat = process.env.OPTISAT_BIN;
    try {
      delete process.env.EGGLOG_BIN;
      delete process.env.OPTISAT_BIN;

      // Without Lean 4.33.1 context: validate_ir, pmu_calibrate, trace_select, and discover (verifyLean=false) all work.
      const srvNoLean = new McpServer(tmpDir);
      try {
        const ir = makeIrBundle("Live.PowAddZero", "pow_add_zero", 1048576);

        const valRes = JSON.parse(
          await srvNoLean.executeTool("lean_superopt_replay", {
            action: "validate_ir",
            irBundle: ir,
          }),
        );
        assert.equal(valRes.schema_version, "lean-analyzer.superopt-ir.v1");
        assert.equal(valRes.valid, true);
        assert.equal(valRes.entry_decl, "Live.PowAddZero");

        const deltaRes = JSON.parse(
          await srvNoLean.executeTool("lean_superopt_replay", {
            action: "pmu_calibrate",
            pmuPayload: { op: "twinlit_delta", real_instr: 1500, twinlit_instr: 500 },
          }),
        );
        assert.equal(deltaRes.schema_version, "lean-kernel-superopt.pmu-calibration.v1");
        assert.equal(deltaRes.delta, 1000);

        const promoRes = JSON.parse(
          await srvNoLean.executeTool("lean_superopt_replay", {
            action: "pmu_calibrate",
            pmuPayload: {
              op: "calibrate",
              real_samples: [[2000, 1800], [2010, 1790], [2020, 1795]],
              twinlit_samples: [[500, 500], [500, 500], [500, 500]],
              aa_pairs: [[1000, 1002], [1001, 1003], [1002, 1001]],
            },
          }),
        );
        assert.equal(promoRes.verdict, "PROMOTE");
        assert.equal(promoRes.aa_ok, true);

        const driftRes = JSON.parse(
          await srvNoLean.executeTool("lean_superopt_replay", {
            action: "pmu_calibrate",
            pmuPayload: {
              op: "calibrate",
              real_samples: [[2000, 1500], [2000, 1500], [2000, 1500]],
              twinlit_samples: [[500, 500], [500, 500], [500, 500]],
              aa_pairs: [[1000, 1100], [1000, 1100], [1000, 1100]],
            },
          }),
        );
        assert.equal(driftRes.verdict, "REJECT_CONTROL_DRIFT");
        assert.equal(driftRes.aa_ok, false);

        const paretoRes = JSON.parse(
          await srvNoLean.executeTool("lean_superopt_replay", {
            action: "pmu_calibrate",
            pmuPayload: {
              op: "evaluate_pareto_workload",
              cost_keys: ["cycles", "mem"],
              candidates: [
                { name: "a", cycles: 10, mem: 5 },
                { name: "b", cycles: 12, mem: 6 },
                { name: "c", cycles: 8, mem: 9 },
                { name: "d", cycles: 5, mem: null },
              ],
            },
          }),
        );
        assert.deepEqual(paretoRes.frontier.map((c) => c.name), ["a", "c"]);

        const shortlistRes = JSON.parse(
          await srvNoLean.executeTool("lean_superopt_replay", {
            action: "pmu_calibrate",
            pmuPayload: {
              op: "guarded_shortlist",
              net_samples: {
                clean_loss: [[130, 131], [132, 133]],
                edge: [[125, 127], [114, 115]],
                second: [[112, 113], [112, 113]],
                first: [[100, 101], [100, 101]],
              },
              aa_deltas: [1, 0],
            },
          }),
        );
        assert.equal(shortlistRes.schema_version, "lean-kernel-superopt.pmu-calibration.v1");
        assert.deepEqual(shortlistRes.ranking, ["first", "second", "edge", "clean_loss"]);
        assert.deepEqual(shortlistRes.leaders, ["first", "second"]);
        assert.deepEqual(shortlistRes.retained, ["first", "second", "edge"]);
        assert.deepEqual(shortlistRes.eliminated, { clean_loss: { first: 28, second: 16 } });

        await assert.rejects(
          srvNoLean.executeTool("lean_superopt_replay", {
            action: "pmu_calibrate",
            pmuPayload: { op: "bad_op" },
          }),
          /Unsupported PMU calibration op/,
        );

        const traceRes = JSON.parse(
          await srvNoLean.executeTool("lean_superopt_replay", {
            action: "trace_select",
            backend: "bnb",
            tracePayload: {
              candidates: [
                { name: "slow", estimated_instructions: 200 },
                { name: "fast", estimated_instructions: 40 },
              ],
            },
          }),
        );
        assert.equal(traceRes.schema_version, "lean-kernel-superopt.trace-select.v1");
        assert.equal(traceRes.candidate, "fast");
        assert.equal(traceRes.objective, 40);

        const pyBin = resolveSuperoptPython(undefined, siblingSuperoptRoot);
        let hasZ3 = false;
        try {
          execFileSync(pyBin, ["-c", "import z3"], { stdio: "ignore", timeout: 5000 });
          hasZ3 = true;
        } catch {
          hasZ3 = false;
        }
        const discoverBackends = hasZ3 ? ["bnb", "z3", "auto"] : ["bnb", "auto"];
        for (const backend of discoverBackends) {
          const discRes = JSON.parse(
            await srvNoLean.executeTool("lean_superopt_replay", {
              action: "discover",
              irBundle: ir,
              backend,
              maxIterations: 4,
            }),
          );
          assert.equal(discRes.schema_version, DISCOVERY_SCHEMA_VERSION);
          assert.equal(discRes.improved, true);
          assert.ok(discRes.rewrite_trace.steps.length >= 1);
          const prepared = prepareDiscoveryReplay(discRes);
          assert.equal(prepared.symbol, SUPEROPT_DISCOVERY_SYMBOL);
        }

        await assert.rejects(
          srvNoLean.executeTool("lean_superopt_replay", {
            action: "discover",
            irBundle: ir,
            backend: "egglog",
          }),
          /egglog/,
        );
        await assert.rejects(
          srvNoLean.executeTool("lean_superopt_replay", {
            action: "discover",
            irBundle: ir,
            backend: "optisat",
          }),
          /optisat/,
        );

        const doubleSqIr = makeDoubleSquaresPortfolioIrBundle("DoubleSquaresPortfolio");
        const portfolioNoLean = JSON.parse(
          await srvNoLean.executeTool("lean_superopt_replay", {
            action: "discover",
            irBundle: doubleSqIr,
            backend: "bnb",
            portfolioLimit: 8,
          }),
        );
        assert.equal(portfolioNoLean.improved, true);
        assert.equal(portfolioNoLean.tied_portfolio?.status, "exhausted");
        assert.equal(portfolioNoLean.tied_portfolio?.candidates?.length, 6);
        assert.equal(portfolioNoLean.tied_portfolio.candidates[0].new_term, portfolioNoLean.new_term);

        const pureUnknownRes = JSON.parse(
          await srvNoLean.executeTool("lean_superopt_replay", {
            action: "discover",
            irBundle: makeUnknownSquareIrBundle("PureUnknownSquare", false),
            backend: "bnb",
          }),
        );
        assert.equal(pureUnknownRes.improved, false);
        assert.equal(pureUnknownRes.new_term, pureUnknownRes.old_term);
        assert.equal(pureUnknownRes.square_regime_status, "UNKNOWN");
        assert.equal(pureUnknownRes.square_proposal, null);

        const algUnknownRes = JSON.parse(
          await srvNoLean.executeTool("lean_superopt_replay", {
            action: "discover",
            irBundle: makeUnknownSquareIrBundle("AlgInsideUnknownSquare", true),
            backend: "bnb",
          }),
        );
        assert.equal(algUnknownRes.improved, true);
        assert.equal(algUnknownRes.new_term, "(Nat.pow (Nat.sub 128 1) 2)");
        assert.equal(algUnknownRes.square_regime_status, "UNKNOWN");
        assert.equal(algUnknownRes.square_proposal, null);

        // verifyLean=true must fail closed without Lean 4.33.1 context
        await assert.rejects(
          srvNoLean.executeTool("lean_superopt_replay", {
            action: "discover",
            irBundle: ir,
            backend: "bnb",
            verifyLean: true,
          }),
          /environment_unavailable: admit Lean 4\.33\.1/,
        );
      } finally {
        srvNoLean.dispose();
      }

      // Live Lean 4.33.1 + ProofReplay.CompactReplay E2E check if installed on host
      const lean433 = path.join(
        os.homedir(),
        ".elan",
        "toolchains",
        "leanprover--lean4---v4.33.1",
        "bin",
        "lean",
      );
      const compactOleanDir = path.join(siblingSuperoptRoot, ".lake", "build", "lib", "lean");
      if (fs.existsSync(lean433) && fs.existsSync(path.join(compactOleanDir, "ProofReplay", "CompactReplay.olean"))) {
        const srvLive = new McpServer(tmpDir, {
          compilerPath: lean433,
          targetVersion: SUPEROPT_REPLAY_LEAN_VERSION,
          moduleRoots: [compactOleanDir],
        });
        try {
          const ir = makeIrBundle("Live.Verify433", "pow_add_zero", 1048576);
          const verifiedRes = JSON.parse(
            await srvLive.executeTool("lean_superopt_replay", {
              action: "discover",
              irBundle: ir,
              backend: "bnb",
              verifyLean: true,
            }),
          );
          assert.equal(verifiedRes.improved, true);
          assert.equal(verifiedRes.lean_verification?.verified, true);
          assert.equal(verifiedRes.lean_verification?.checked, true);
          assert.equal(verifiedRes.lean_verification?.passed, true);
          assert.ok(!verifiedRes.lean_verification?.axioms?.includes("sorryAx"));

          const verifiedPortfolioRes = JSON.parse(
            await srvLive.executeTool("lean_superopt_replay", {
              action: "discover",
              irBundle: makeDoubleSquaresPortfolioIrBundle("DoubleSquaresPortfolioLive"),
              backend: "bnb",
              portfolioLimit: 8,
              verifyLean: true,
            }),
          );
          assert.equal(verifiedPortfolioRes.improved, true);
          assert.equal(verifiedPortfolioRes.tied_portfolio?.status, "exhausted");
          assert.equal(verifiedPortfolioRes.tied_portfolio?.candidates?.length, 6);
          assert.equal(verifiedPortfolioRes.lean_verification?.verified, true);
          assert.equal(verifiedPortfolioRes.lean_verification?.checked, true);
          assert.equal(verifiedPortfolioRes.lean_verification?.passed, true);
          assert.equal(verifiedPortfolioRes.lean_verification?.portfolio_checked_count, 6);
          assert.equal(verifiedPortfolioRes.lean_verification?.portfolio_verified_count, 6);
          assert.ok(!verifiedPortfolioRes.lean_verification?.axioms?.includes("sorryAx"));
          for (const cand of verifiedPortfolioRes.tied_portfolio.candidates) {
            assert.equal(cand.lean_verification?.verified, true);
            assert.equal(cand.lean_verification?.checked, true);
            assert.equal(cand.lean_verification?.passed, true);
            assert.ok(!cand.lean_verification?.axioms?.includes("sorryAx"));
          }

          const verifiedUnknownAlgRes = JSON.parse(
            await srvLive.executeTool("lean_superopt_replay", {
              action: "discover",
              irBundle: makeUnknownSquareIrBundle("AlgInsideUnknownSquareLive", true),
              backend: "bnb",
              verifyLean: true,
            }),
          );
          assert.equal(verifiedUnknownAlgRes.improved, true);
          assert.equal(verifiedUnknownAlgRes.new_term, "(Nat.pow (Nat.sub 128 1) 2)");
          assert.equal(verifiedUnknownAlgRes.square_regime_status, "UNKNOWN");
          assert.equal(verifiedUnknownAlgRes.lean_verification?.verified, true);
          assert.equal(verifiedUnknownAlgRes.lean_verification?.passed, true);
        } finally {
          srvLive.dispose();
        }
      }

      // Direct exported TS helper smoke check
      const directValidate = await runSuperoptValidateIr({ irBundle: makeIrBundle("Direct.Val", "add_zero") });
      assert.equal(directValidate.valid, true);
      const directDiscover = await runSuperoptDiscoverRewrites({ irBundle: makeIrBundle("Direct.Disc"), backend: "bnb" });
      assert.equal(directDiscover.improved, true);
      const directPmu = await runSuperoptPmuCalibrate({ pmuPayload: { op: "twinlit_delta", real_instr: 50, twinlit_instr: 10 } });
      assert.equal(directPmu.delta, 40);
      const directTrace = await runSuperoptTraceSelect({
        backend: "bnb",
        tracePayload: [{ name: "a", estimated_instructions: 10 }],
      });
      assert.equal(directTrace.candidate, "a");
    } finally {
      if (prevEgglog !== undefined) process.env.EGGLOG_BIN = prevEgglog;
      if (prevOptisat !== undefined) process.env.OPTISAT_BIN = prevOptisat;
      fs.rmSync(tmpDir, { recursive: true, force: true });
    }
  },
);

test("package.json files allowlist ships runtime assets and excludes src, tests, bench, formal, and graph archives", () => {
  const pkgPath = path.resolve(import.meta.dirname, "..", "package.json");
  const pkg = JSON.parse(fs.readFileSync(pkgPath, "utf8"));
  assert.ok(Array.isArray(pkg.files), "package.json must define an explicit files allowlist");
  assert.equal(pkg.scripts?.prepack, "npm run build");

  const npmCli = process.env.npm_execpath || (process.platform === "win32"
    ? path.join(path.dirname(process.execPath), "node_modules", "npm", "bin", "npm-cli.js")
    : undefined);
  const packArgs = ["pack", "--dry-run", "--ignore-scripts", "--json"];
  const packOut = execFileSync(npmCli ? process.execPath : "npm", npmCli ? [npmCli, ...packArgs] : packArgs, {
    cwd: path.resolve(import.meta.dirname, ".."),
    encoding: "utf8",
  });
  const [{ files }] = JSON.parse(packOut);
  const paths = new Set(files.map((f) => f.path));

  for (const required of [
    "package.json",
    "dist/index.js",
    "dist/superopt_replay.js",
    "bin/lean-lsp-mcp.js",
    "bin/lean-rules.js",
    "bin/lean-analyzer",
    "data/lean_analyzer.wasm",
    "data/itp-ontology/MANIFEST.json",
    "rules/lean-naming-hygiene.yml",
    "USER_GUIDE.md",
  ]) {
    assert.ok(paths.has(required), `Expected tarball to include ${required}`);
  }

  for (const p of paths) {
    assert.ok(!p.startsWith("src/"), `Tarball must exclude src/: ${p}`);
    assert.ok(!p.startsWith("tests/"), `Tarball must exclude tests/: ${p}`);
    assert.ok(!p.startsWith("test/"), `Tarball must exclude test/: ${p}`);
    assert.ok(!p.startsWith("bench/"), `Tarball must exclude bench/: ${p}`);
    assert.ok(!p.startsWith("formal/"), `Tarball must exclude formal/: ${p}`);
    assert.ok(!p.startsWith(".github/"), `Tarball must exclude .github/: ${p}`);
    assert.ok(!/\.(kz|kuzu)(\.xz)?$/i.test(p), `Tarball must exclude graph archive: ${p}`);
  }
});
