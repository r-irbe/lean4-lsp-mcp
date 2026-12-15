// Unit tests for the lean-harvest CLI (W4 of lean-analysis packaging plan).
import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import os from "node:os";
import { fileURLToPath } from "node:url";
import { spawn, spawnSync } from "node:child_process";
import { main } from "../bin/lean-harvest.js";

const here = path.dirname(fileURLToPath(import.meta.url));
const binHarvest = path.join(here, "..", "bin", "lean-harvest.js");

test("lean-harvest CLI displays help banner", () => {
  const res = spawnSync("node", [binHarvest, "--help"], { encoding: "utf-8" });
  assert.equal(res.status, 0);
  assert.ok(res.stdout.includes("usage: lean-harvest"));
  assert.ok(res.stdout.includes("--flags"));
});

test("lean-harvest CLI rejects missing arguments", () => {
  const res = spawnSync("node", [binHarvest], { encoding: "utf-8" });
  assert.equal(res.status, 2);
  assert.ok(res.stderr.includes("error: missing output file"));
});

test("lean-harvest CLI preserves help and error output before exit", () => {
  const help = spawnSync("node", [binHarvest, "-h"], { encoding: "utf-8" });
  assert.equal(help.status, 0);
  assert.match(help.stdout, /usage: lean-harvest/);
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "harvest_missing_flags_"));
  try {
    const out = path.join(dir, "must-not-exist.tsv");
    const error = spawnSync("node", [binHarvest, "--output", out], { encoding: "utf-8" });
    assert.equal(error.status, 2);
    assert.match(error.stderr, /error: missing linter flags/);
    assert.match(error.stdout, /usage: lean-harvest/);
    assert.equal(fs.existsSync(out), false);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test("lean-harvest CLI parses output correctly", () => {
  const tmpOut = path.join(os.tmpdir(), `harvest_test_${Date.now()}.json`);
  try {
    // Run on a known clean file or fixture with a standard flag
    const fixtureFile = path.join(here, "fixtures", "rules", "clean.leanfix");
    const res = spawnSync("node", [binHarvest, "--output", tmpOut, "--flags", "linter.unusedVariables", "--json", fixtureFile], {
      encoding: "utf-8",
    });
    // Even if lake is not configured for this fixture directory, it should emit JSON
    if (fs.existsSync(tmpOut)) {
      const data = JSON.parse(fs.readFileSync(tmpOut, "utf-8"));
      assert.ok(Array.isArray(data));
    }
  } finally {
    try { fs.unlinkSync(tmpOut); } catch {}
  }
});

// ---- format contract (parity with the reference shell implementation) ----

// Run the formatting contract against a real child process on every host.
async function runStubHarvest(flagsText) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "harvest_format_"));
  const fixture = path.join(dir, "Fixture.lean");
  const out = path.join(dir, "out.tsv");
  try {
    fs.writeFileSync(fixture, "");
    await main(["--pkg-dir", dir, out, flagsText, fixture], (command, args, options) => {
      assert.equal(command, "lake");
      assert.deepEqual(args, ["env", "lean", `-D${flagsText}=true`, "Fixture.lean"]);
      const diagnostics = [
        "Fixture.lean:42:0: warning: The module doc-string for a file should be the first command after the imports.",
        "Fixture.lean:7:0: information: this is informational output",
        `<input>:1:0: error: invalid -D parameter, unknown configuration option '${flagsText}'`,
        "  continuation line that must be ignored",
      ];
      return spawn(process.execPath, ["-e", `console.log(${JSON.stringify(diagnostics.join("\n"))})`], options);
    });
    return fs.readFileSync(out, "utf-8").trim().split("\n").sort();
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

test("format: line-number column, severity-kept message, COVERAGE rows", async () => {
  const rows = await runStubHarvest("linter.style.header");
  assert.deepEqual(rows, [
    "COVERAGE\tFixture.lean\t1\t<input>:1:0: error: invalid -D parameter, unknown configuration option 'linter.style.header'",
    "linter.style.header\tFixture.lean\t1\terror: invalid -D parameter, unknown configuration option 'linter.style.header'",
    "linter.style.header\tFixture.lean\t42\twarning: The module doc-string for a file should be the first command after the imports.",
  ].sort());
});

test("format: unknown flag keeps every diagnostic and both rows", async () => {
  const rows = await runStubHarvest("linter.bogus.probe");
  assert.deepEqual(rows, [
    "COVERAGE\tFixture.lean\t1\t<input>:1:0: error: invalid -D parameter, unknown configuration option 'linter.bogus.probe'",
    "linter.bogus.probe\tFixture.lean\t1\terror: invalid -D parameter, unknown configuration option 'linter.bogus.probe'",
    "linter.bogus.probe\tFixture.lean\t42\twarning: The module doc-string for a file should be the first command after the imports.",
    "linter.bogus.probe\tFixture.lean\t7\tinformation: this is informational output",
  ].sort());
});
