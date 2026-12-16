// Fixture tests for the lean-rules declarative lint runner (24-rule consolidated corpus):
// the violation fixture must trip the expected institutional rules; the clean fixture must
// produce zero findings at default warning threshold; and every *-test.yml valid/invalid case
// must match its target rule with zero regex compilation warnings.
import test from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import yaml from "js-yaml";
import { CliUsageError, maskLeanNonCode, parseArgs, runScan, toJsRegex } from "../bin/lean-rules.js";

const here = path.dirname(fileURLToPath(import.meta.url));
const cliPath = path.join(here, "..", "bin", "lean-rules.js");
const rulesDir = path.join(here, "..", "rules");
const violation = path.join(here, "fixtures", "rules", "violation.leanfix");
const clean = path.join(here, "fixtures", "rules", "clean.leanfix");
const ruleTestsDir = path.join(here, "fixtures", "rules", "rule-tests");

test("npm-style symlink launchers run the CLI entry point", { skip: process.platform === "win32" }, () => {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "lean-cli-links-"));
  try {
    for (const name of ["lean-rules", "lean-autoslim", "lean-tree-shake"]) {
      const link = path.join(tmp, name);
      fs.symlinkSync(path.join(here, "..", "bin", name + ".js"), link);
      const result = spawnSync(process.execPath, [link, "--help"], { encoding: "utf-8", timeout: 10000 });
      assert.ifError(result.error);
      assert.equal(result.status, 0, result.stderr);
      assert.match(result.stdout + result.stderr, new RegExp("usage: " + name, "i"));
    }
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
});

test("consolidated 16-rule core corpus and 24-rule full corpus load with zero compile warnings", () => {
  const coreRes = runScan({ rulesDir, targets: [clean], minSeverity: "info", profile: "core" });
  assert.equal(coreRes.ruleCount, 16, `expected 16 core rules, got ${coreRes.ruleCount}`);
  assert.deepEqual(coreRes.warnings ?? [], [], `unexpected rule warnings: ${JSON.stringify(coreRes.warnings)}`);

  const allRes = runScan({ rulesDir, targets: [clean], minSeverity: "info", profile: "all" });
  assert.equal(allRes.ruleCount, 24, `expected 24 total rules under --profile=all, got ${allRes.ruleCount}`);
  assert.deepEqual(allRes.warnings ?? [], [], `unexpected rule warnings: ${JSON.stringify(allRes.warnings)}`);
  assert.deepEqual(allRes.compileWarnRules ?? [], [], `unexpected compile warnings: ${JSON.stringify(allRes.compileWarnRules)}`);
});

test("violation fixture trips the expected rule ids", () => {
  const { findings } = runScan({ rulesDir, targets: [violation] });
  const ids = new Set(findings.map((f) => f.ruleId));
  for (const expected of [
    "rule-lean-no-sorry-cheat",
    "rule-lean-no-uncertified-axiom",
    "rule-lean-no-redundant-idempotent-tactic",
    "rule-lean-no-unbounded-heartbeats",
    "rule-lean-max-import-depth",
  ]) {
    assert.ok(ids.has(expected), `missing finding: ${expected} (got: ${[...ids].join(", ")})`);
  }
  for (const f of findings) {
    assert.ok(f.file.endsWith("violation.leanfix"), `finding leaked to another file: ${f.file}`);
  }
  const sorry = findings.find((f) => f.ruleId === "rule-lean-no-sorry-cheat");
  assert.equal(sorry.severity, "error");
});

test("clean fixture produces zero findings at default warning floor", () => {
  const { findings } = runScan({ rulesDir, targets: [clean] });
  assert.equal(findings.length, 0, `clean fixture flagged: ${JSON.stringify(findings, null, 2)}`);
});

test("severity floor filters warnings", () => {
  const { findings } = runScan({ rulesDir, targets: [violation], minSeverity: "error" });
  for (const f of findings) assert.equal(f.severity, "error");
  assert.ok(findings.some((f) => f.ruleId === "rule-lean-no-sorry-cheat"));
});

test("all 7 O6 rule-test YAML suites pass valid and invalid cases (plus 500+ line proof check)", () => {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "lean-rule-tests-"));
  try {
    const suiteFiles = fs
      .readdirSync(ruleTestsDir)
      .filter((f) => f.endsWith(".yml"))
      .sort();
    assert.equal(suiteFiles.length, 7);

    for (const sf of suiteFiles) {
      const doc = yaml.load(fs.readFileSync(path.join(ruleTestsDir, sf), "utf-8"));
      const ruleId = doc.id;
      assert.ok(ruleId, `missing id in ${sf}`);

      for (const [idx, snippet] of (doc.valid ?? []).entries()) {
        const fp = path.join(tmp, `${sf}-valid-${idx}.leanfix`);
        fs.writeFileSync(fp, snippet);
        const { findings, warnings } = runScan({ rulesDir, targets: [fp], minSeverity: "info" });
        assert.deepEqual(warnings ?? [], [], `${sf} valid[${idx}] emitted compile warnings`);
        const hit = findings.filter((f) => f.ruleId === ruleId);
        assert.equal(
          hit.length,
          0,
          `${sf} valid[${idx}] falsely flagged ${ruleId}: ${JSON.stringify(hit)}`,
        );
      }

      for (const [idx, snippet] of (doc.invalid ?? []).entries()) {
        const fp = path.join(tmp, `${sf}-invalid-${idx}.leanfix`);
        fs.writeFileSync(fp, snippet);
        const { findings, warnings } = runScan({ rulesDir, targets: [fp], minSeverity: "info" });
        assert.deepEqual(warnings ?? [], [], `${sf} invalid[${idx}] emitted compile warnings`);
        const hit = findings.filter((f) => f.ruleId === ruleId);
        assert.ok(
          hit.length >= 1,
          `${sf} invalid[${idx}] failed to trip ${ruleId} (got: ${findings.map((f) => f.ruleId).join(", ")})`,
        );
      }
    }

    // Synthetic >500-line proof check for rule-lean-proof-length
    const longProofPath = path.join(tmp, "long-proof.leanfix");
    const bodyLines = Array.from({ length: 505 }, () => "  skip").join("\n");
    fs.writeFileSync(longProofPath, `theorem huge_proof (n : Nat) : n = n := by\n${bodyLines}\n  rfl\n`);
    const { findings } = runScan({ rulesDir, targets: [longProofPath] });
    assert.ok(
      findings.some((f) => f.ruleId === "rule-lean-proof-length"),
      "expected rule-lean-proof-length to fire on >500-line proof",
    );
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
});

test("proof length stops at the next command and ignores trailing prose", () => {
  const work = fs.mkdtempSync(path.join(os.tmpdir(), "lean-proof-span-"));
  try {
    const target = path.join(work, "bounded.lean");
    const short = "theorem short : True := by\n  trivial\n";
    const next = "def unrelated :=\n" + "  -- unrelated\n".repeat(505) + "  true\n";
    const findings = (source) => {
      fs.writeFileSync(target, source);
      return runScan({ rulesDir, targets: [target] }).findings
        .filter((finding) => finding.ruleId === "rule-lean-proof-length")
        .map((finding) => finding.line);
    };
    assert.deepEqual(findings(short + "\n".repeat(502) + next), []);
    assert.deepEqual(findings(short + "/-\n" + "  proof prose\n".repeat(505) + "-/\n" + next), []);
    const first = "section\n  theorem first : True := by\n" + "    skip\n".repeat(499) + "    trivial\n";
    const second = "  @[simp] theorem second : True :=\n    by\n";
    const body = "      skip\n".repeat(500);
    assert.deepEqual(findings(first + second + "      trivial\nend\n"), []);
    assert.deepEqual(findings(first + second + body + "      trivial\nend\n"), [503]);
    const nested = "theorem header (h : True := by\n" + "  skip\n".repeat(505) + "  trivial) : True := by\n  exact h\n";
    assert.deepEqual(findings(nested), []);
  } finally {
    fs.rmSync(work, { recursive: true, force: true });
  }
});

test("parseArgs accepts inline --flag=value, space-separated --profile kernel, and rejects unknown flags", () => {
  const inline = parseArgs([
    "--profile=kernel",
    "--min-severity=error",
    "--rules=/tmp/r1",
    "--config=/tmp/lean-project.toml",
    "--json",
    "Foo.lean",
  ]);
  assert.equal(inline.profile, "kernel");
  assert.equal(inline.minSeverity, "error");
  assert.deepEqual(inline.rulesDirs, ["/tmp/r1"]);
  assert.equal(inline.config, "/tmp/lean-project.toml");
  assert.equal(inline.json, true);
  assert.deepEqual(inline.targets, ["Foo.lean"]);

  const spaced = parseArgs(["--profile", "all", "--", "--literal-file.lean"]);
  assert.equal(spaced.profile, "all");
  assert.deepEqual(spaced.targets, ["--literal-file.lean"]);

  assert.throws(() => parseArgs(["--unknown-flag"]), CliUsageError);
  assert.throws(() => parseArgs(["--profile=bogus"]), CliUsageError);
  assert.throws(() => parseArgs(["--profile="]), CliUsageError);
  assert.throws(() => parseArgs(["--min-severity"]), CliUsageError);
});

test("kernel profile activates rule-lean-kernel-submission-gate via runScan and CLI --profile=kernel while default stays clean", () => {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "lean-kernel-profile-"));
  try {
    const cleanKernel = path.join(tmp, "CleanKernel.leanfix");
    fs.writeFileSync(
      cleanKernel,
      [
        "def impl (n : Nat) : Nat := n + 1",
        "theorem impl_correct (n : Nat) : impl n = n + 1 := by",
        "  omega",
      ].join("\n"),
    );

    const kernelCases = [
      ["bv_decide.leanfix", "theorem bad_bv (x : BitVec 8) : x = x := by\n  bv_decide\n"],
      ["partial_def.leanfix", "partial def loop (n : Nat) : Nat := loop n\n"],
      ["unsafe_def.leanfix", "unsafe def rawCast (n : Nat) : Nat := n\n"],
      ["implemented_by.leanfix", "def fast (n : Nat) : Nat := n\n@[implemented_by fast]\ndef slow (n : Nat) : Nat := n\n"],
      ["extern_attr.leanfix", '@[extern "c_fn"]\nopaque extFn : Nat -> Nat\n'],
      ["of_reduce_bool.leanfix", 'theorem bad_reduce : 1 = 1 := Lean.ofReduceBool true rfl\n'],
      ["of_reduce_nat.leanfix", 'theorem bad_nat : 1 = 1 := Lean.ofReduceNat 0 rfl\n'],
      ["trust_compiler.leanfix", 'theorem bad_tc : 1 = 1 := Lean.trustCompiler\n'],
      ["skip_kernel_tc.leanfix", 'set_option debug.skipKernelTC true\ntheorem bad_skip : 1 = 1 := rfl\n'],
      ["sorry_ax.leanfix", 'theorem bad_sorry : 1 = 2 := sorryAx (1 = 2) false\n'],
    ];

    // Auto-resolved bundled rulesDir when omitted in runScan:
    const defaultClean = runScan({ targets: [cleanKernel] });
    assert.equal(defaultClean.profile, "default");
    assert.equal(defaultClean.ruleCount, 16);
    assert.equal(defaultClean.findings.length, 0);

    const coreCleanCli = spawnSync(process.execPath, [cliPath, "--profile=core", "--json", cleanKernel], {
      encoding: "utf-8",
    });
    assert.equal(coreCleanCli.status, 0, coreCleanCli.stderr);
    const coreCleanJson = JSON.parse(coreCleanCli.stdout);
    assert.equal(coreCleanJson.profile, "core");
    assert.equal(coreCleanJson.ruleCount, 16);

    const kernelCleanCli = spawnSync(process.execPath, [cliPath, "--profile=kernel", "--json", cleanKernel], {
      encoding: "utf-8",
    });
    assert.equal(kernelCleanCli.status, 0, kernelCleanCli.stderr);
    const kernelCleanJson = JSON.parse(kernelCleanCli.stdout);
    assert.equal(kernelCleanJson.profile, "kernel");
    assert.equal(kernelCleanJson.ruleCount, 18);
    assert.equal(kernelCleanJson.findings.length, 0);

    const fluidClean = runScan({ targets: [cleanKernel], profile: "fluid-pde" });
    assert.equal(fluidClean.ruleCount, 21);

    // P2M profile + paths: glob filtering (`**/Theorems/**`, `**/Interface/**`)
    const p2mOutside = path.join(tmp, "Basic.leanfix");
    const p2mInsideDir = path.join(tmp, "Theorems");
    fs.mkdirSync(p2mInsideDir, { recursive: true });
    const p2mInside = path.join(p2mInsideDir, "Card.leanfix");
    const p2mHeavyBody = [
      "theorem heavy_card (n : Nat) : n + 0 = n := by",
      "  have h1 : n = n := rfl",
      "  have h2 : 0 = 0 := rfl",
      "  have h3 : n + 0 = n := by omega",
      "  exact h3",
    ].join("\n");
    fs.writeFileSync(p2mOutside, p2mHeavyBody);
    fs.writeFileSync(p2mInside, p2mHeavyBody);

    const p2mOutsideRes = runScan({ targets: [p2mOutside], profile: "p2m", minSeverity: "info" });
    assert.equal(p2mOutsideRes.ruleCount, 17);
    assert.equal(
      p2mOutsideRes.findings.filter((f) => f.ruleId === "rule-lean-p2m-card-conformance").length,
      0,
      "Basic.leanfix outside Theorems/ or Interface/ must be skipped by paths: filter"
    );

    const p2mInsideRes = runScan({ targets: [p2mInside], profile: "p2m", minSeverity: "info" });
    assert.ok(
      p2mInsideRes.findings.some((f) => f.ruleId === "rule-lean-p2m-card-conformance"),
      "Theorems/Card.leanfix must match paths: filter under --profile=p2m"
    );

    for (const [name, source] of kernelCases) {
      const fp = path.join(tmp, name);
      fs.writeFileSync(fp, source);

      // Default profile leaves kernel-only constructs unflagged:
      const defRes = runScan({ targets: [fp], profile: "default" });
      assert.equal(
        defRes.findings.filter((f) => f.ruleId === "rule-lean-kernel-submission-gate").length,
        0,
        `${name} unexpectedly flagged under default profile`,
      );

      // Kernel profile flags every forbidden construct via CLI `--profile=kernel`:
      const cliRes = spawnSync(process.execPath, [cliPath, "--profile=kernel", "--json", fp], {
        encoding: "utf-8",
      });
      assert.equal(cliRes.status, 1, `expected exit 1 for ${name}, got ${cliRes.status}: ${cliRes.stderr}`);
      const parsed = JSON.parse(cliRes.stdout);
      assert.ok(
        parsed.findings.some((f) => f.ruleId === "rule-lean-kernel-submission-gate"),
        `${name} failed to trip rule-lean-kernel-submission-gate under --profile=kernel`,
      );
    }

    const badFlagCli = spawnSync(process.execPath, [cliPath, "--profile=bogus", cleanKernel], {
      encoding: "utf-8",
    });
    assert.equal(badFlagCli.status, 2);

    // lean-project.toml [profile].default = "kernel" auto-enables kernel profile when --profile is omitted,
    // while an explicit --profile=default overrides it.
    const cfgDir = path.join(tmp, "cfg-kernel");
    fs.mkdirSync(cfgDir, { recursive: true });
    fs.writeFileSync(path.join(cfgDir, "lean-project.toml"), '[profile]\ndefault = "kernel"\n');
    const cfgTarget = path.join(cfgDir, "Sub.leanfix");
    fs.writeFileSync(cfgTarget, "theorem bad_bv (x : BitVec 8) : x = x := by\n  bv_decide\n");

    const autoCfgScan = runScan({ targets: [cfgTarget] });
    assert.equal(autoCfgScan.profile, "kernel");
    assert.ok(autoCfgScan.findings.some((f) => f.ruleId === "rule-lean-kernel-submission-gate"));

    const autoCfgCli = spawnSync(process.execPath, [cliPath, "--json", cfgTarget], { encoding: "utf-8" });
    assert.equal(autoCfgCli.status, 1, autoCfgCli.stderr);
    const autoCfgJson = JSON.parse(autoCfgCli.stdout);
    assert.equal(autoCfgJson.profile, "kernel");
    assert.ok(autoCfgJson.findings.some((f) => f.ruleId === "rule-lean-kernel-submission-gate"));

    const overrideCli = spawnSync(process.execPath, [cliPath, "--profile=default", "--json", cfgTarget], {
      encoding: "utf-8",
    });
    assert.equal(overrideCli.status, 0, overrideCli.stderr);
    const overrideJson = JSON.parse(overrideCli.stdout);
    assert.equal(overrideJson.profile, "default");
    assert.equal(overrideJson.findings.length, 0);

    const rulesDir = path.join(tmp, "cfg-rules-kernel");
    fs.mkdirSync(rulesDir, { recursive: true });
    fs.writeFileSync(path.join(rulesDir, "lean-project.toml"), '[rules]\nprofile = "kernel"\n');
    const rulesTarget = path.join(rulesDir, "Sub.leanfix");
    fs.writeFileSync(rulesTarget, "theorem bad_bv (x : BitVec 8) : x = x := by\n  bv_decide\n");
    const rulesScan = runScan({ targets: [rulesTarget] });
    assert.equal(rulesScan.profile, "kernel");
    assert.ok(rulesScan.findings.some((f) => f.ruleId === "rule-lean-kernel-submission-gate"));

    const sairScan = runScan({ targets: [rulesTarget], profile: "sair" });
    assert.equal(sairScan.profile, "sair");
    assert.ok(sairScan.findings.some((f) => f.ruleId === "rule-lean-kernel-submission-gate"));
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
});

test("toJsRegex hoists leading flags safely and rejects mid-pattern or ES2025 scoped modifiers", () => {
  const leadI = toJsRegex("(?i)Foo");
  assert.ok(leadI instanceof RegExp);
  assert.ok(leadI.flags.includes("i"));
  assert.equal(leadI.test("foo"), true);

  const leadMulti = toJsRegex("(?m)(?is)Foo");
  assert.ok(leadMulti instanceof RegExp);
  assert.ok(leadMulti.flags.includes("i") && leadMulti.flags.includes("s"));

  const dupFlags = toJsRegex("(?i)(?i)Foo");
  assert.ok(dupFlags instanceof RegExp);
  assert.equal(dupFlags.test("FOO"), true);

  const validGroups = toJsRegex("(?:a)(?=b)(?!c)(?<=d)(?<!e)(?<g>f)");
  assert.ok(validGroups instanceof RegExp);

  assert.ok(toJsRegex("\\(?i\\)") instanceof RegExp);
  assert.ok(toJsRegex("[(?i)]") instanceof RegExp);

  for (const bad of ["foo(?i)bar", "(?-i)foo", "(?i:foo)bar", "foo(?m)bar", "foo(?s)bar"]) {
    assert.equal(toJsRegex(bad), null, `expected null for ${bad}`);
  }
});

test("compileWarnRules flags composite any/all and string-shorthand rules with any uncompilable branch", () => {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "lean-compile-warn-"));
  try {
    const rDir = path.join(tmp, "rules");
    fs.mkdirSync(rDir, { recursive: true });
    fs.writeFileSync(
      path.join(rDir, "any-partial.yml"),
      [
        "id: rule-test-any-partial",
        "language: Lean",
        "severity: warning",
        "message: test",
        "rule:",
        "  any:",
        '    - regex: "valid"',
        '    - regex: "foo(?i)bar"',
      ].join("\n"),
    );
    fs.writeFileSync(
      path.join(rDir, "all-partial.yml"),
      [
        "id: rule-test-all-partial",
        "language: Lean",
        "severity: warning",
        "message: test",
        "rule:",
        "  all:",
        '    - regex: "valid"',
        '    - regex: "broken["',
      ].join("\n"),
    );
    fs.writeFileSync(
      path.join(rDir, "shorthand.yml"),
      [
        "id: rule-test-shorthand",
        "language: Lean",
        "severity: warning",
        "message: test",
        "rule:",
        "  any:",
        '    - "valid"',
        '    - "foo(?i)bar"',
      ].join("\n"),
    );
    const target = path.join(tmp, "Sample.leanfix");
    fs.writeFileSync(target, "def ok : Nat := 1\n");
    const res = runScan({ rulesDir: rDir, targets: [target] });
    assert.deepEqual(
      res.compileWarnRules.sort(),
      ["rule-test-all-partial", "rule-test-any-partial", "rule-test-shorthand"],
    );
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
});

test("maskLeanNonCode preserves exact length when unterminated string ends with backslash at EOF", () => {
  const input = 'def s := "abc\\';
  const masked = maskLeanNonCode(input);
  assert.equal(masked.length, input.length);
  assert.equal(masked, "def s :=      ");
});

test("rule-lean-naming-hygiene fires on hidden Unicode, non-leading BOM, homoglyphs, and workstation paths under kernel profile", () => {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "lean-naming-hygiene-"));
  try {
    const positives = [
      ["zwsp.leanfix", "def f\u200boo := 1\n", 1],
      ["rlo.leanfix", "-- \u202e evil\n", 1],
      ["tag.leanfix", "-- \uDB40\uDC01\n", 1],
      ["bom-offset1.leanfix", " \uFEFFdef x := 1\n", 1],
      ["bom-line2.leanfix", "def a := 1\n\uFEFFdef b := 2\n", 2],
      ["cyrillic-mix.leanfix", "def f\u043eo := 1\n", 1],
      ["cyrillic-single.leanfix", "def \u0430 := 1\n", 1],
      ["greek-cap-alpha.leanfix", "def \u0391lpha := 1\n", 1],
      ["greek-omicron.leanfix", "def f\u03bfo := 1\n", 1],
      ["linux-home.leanfix", "/- from /home/alice/project -/\n", 1],
      ["macos-users.leanfix", "-- /Users/alice/repo\n", 1],
      ["file-uri-linux-home.leanfix", "-- see file:///home/alice/repo/foo.lean\n", 1],
      ["file-uri-macos-users.leanfix", "-- see file:///Users/alice/repo/foo.lean\n", 1],
      ["win-users-comment.leanfix", "-- C:\\Users\\alice\\project\n", 1],
      ["win-users-string.leanfix", 'def p := "C:\\\\Users\\\\alice\\\\project"\n', 1],
    ];

    for (const [fname, src, expectedLine] of positives) {
      const fp = path.join(tmp, fname);
      fs.writeFileSync(fp, src, "utf-8");

      const defRes = runScan({ rulesDir, targets: [fp], profile: "default" });
      assert.equal(
        defRes.findings.filter((f) => f.ruleId === "rule-lean-naming-hygiene").length,
        0,
        `${fname} must not fire rule-lean-naming-hygiene under default profile`,
      );

      for (const prof of ["kernel", "all"]) {
        const res = runScan({ rulesDir, targets: [fp], profile: prof });
        const hits = res.findings.filter((f) => f.ruleId === "rule-lean-naming-hygiene");
        assert.equal(hits.length, 1, `${fname} failed to fire under --profile=${prof}`);
        assert.equal(hits[0].line, expectedLine, `${fname} line mismatch`);
      }
    }

    const negatives = [
      ["bom-offset0.leanfix", "\uFEFFdef x : Nat := 1\n"],
      ["greek-math-ident.leanfix", "def \u03b1_mul_\u03b2 (\u03b1 \u03b2 : Nat) : Nat := \u03b1 * \u03b2\n"],
      ["ascii-row12.leanfix", "def row12 : Nat := 12\n"],
      ["clean-math-doc.leanfix", "/-- Proves \u03b1_mul_\u03b2 for all \u03b1 \u03b2 : Nat. -/\ndef ok : Nat := 0\n"],
      ["url-home.leanfix", "-- see https://example.com/home/docs\n"],
    ];

    for (const [fname, src] of negatives) {
      const fp = path.join(tmp, fname);
      fs.writeFileSync(fp, src, "utf-8");
      const res = runScan({ rulesDir, targets: [fp], profile: "kernel" });
      const hits = res.findings.filter((f) => f.ruleId === "rule-lean-naming-hygiene");
      assert.equal(hits.length, 0, `${fname} falsely triggered rule-lean-naming-hygiene: ${JSON.stringify(hits)}`);
    }
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
});

test("--json output survives a slow pipe reader (no truncation at the 64 KiB pipe buffer)", { skip: process.platform === "win32" }, () => {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "lean-rules-flush-"));
  try {
    for (let i = 0; i < 400; i++) {
      fs.writeFileSync(path.join(tmp, `F${i}.lean`), `theorem t${i} : ${i} = ${i} := by\n  sorry\n`, "utf-8");
    }
    // The reader starts draining only after the engine has finished; an
    // immediate process.exit() there drops everything past one pipe buffer.
    const q = (s) => `'${s.replace(/'/g, "'\\''")}'`;
    const res = spawnSync(
      "/bin/sh",
      ["-c", `${q(process.execPath)} ${q(cliPath)} ${q(tmp)} --json --profile=default 2>/dev/null | (sleep 0.5; cat)`],
      { encoding: "utf-8", maxBuffer: 16 * 1024 * 1024 },
    );
    assert.equal(res.status, 0, res.stderr);
    assert.ok(res.stdout.length > 65_536, `fixture must exceed one pipe buffer, got ${res.stdout.length} B`);
    const report = JSON.parse(res.stdout);
    assert.equal(report.fileCount, 400);
    assert.equal(report.findings.filter((f) => f.ruleId === "rule-lean-no-sorry-cheat").length, 400);
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
});

test("rule-lean-no-unbounded-heartbeats catches maxRecDepth 0 and ignores bounded values or comments", () => {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "lean-unbounded-budget-"));
  try {
    const badRec = path.join(tmp, "bad_rec.leanfix");
    fs.writeFileSync(badRec, "set_option maxRecDepth 0 in\ndef f : Nat := 1\n");
    const badRes = runScan({ rulesDir, targets: [badRec] });
    assert.ok(
      badRes.findings.some((f) => f.ruleId === "rule-lean-no-unbounded-heartbeats"),
      `expected rule-lean-no-unbounded-heartbeats on maxRecDepth 0 (got: ${JSON.stringify(badRes.findings)})`,
    );

    const okRec = path.join(tmp, "ok_rec.leanfix");
    fs.writeFileSync(okRec, "set_option maxRecDepth 2000\n-- set_option maxRecDepth 0\ndef f : Nat := 1\n");
    const okRes = runScan({ rulesDir, targets: [okRec] });
    assert.equal(
      okRes.findings.filter((f) => f.ruleId === "rule-lean-no-unbounded-heartbeats").length,
      0,
      `bounded/commented maxRecDepth falsely flagged: ${JSON.stringify(okRes.findings)}`,
    );
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
});
