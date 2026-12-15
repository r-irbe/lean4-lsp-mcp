// Parity tests for tools/check-rule-catalog.mjs: the shipped catalog matches the
// shipped rule corpus, and every drift class (uncataloged YAML, orphan entry,
// severity mismatch, a YAML lean-rules would silently skip) fails closed.
import test from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { CATALOG_FILE, checkRuleCatalog, parseCatalogArgs } from "../tools/check-rule-catalog.mjs";
import { runScan } from "../bin/lean-rules.js";

const here = path.dirname(fileURLToPath(import.meta.url));
const rulesDir = path.join(here, "..", "rules");
const cliPath = path.join(here, "..", "tools", "check-rule-catalog.mjs");
const clean = path.join(here, "fixtures", "rules", "clean.leanfix");

const RULE_YAML = (id, severity = "error", language = "Lean") =>
  `id: ${id}\nlanguage: ${language}\nseverity: ${severity}\nmessage: "sample"\nrule:\n  regex: "\\\\bsorry\\\\b"\n`;

function entry(ruleId, file, overrides = {}) {
  return {
    rule_id: ruleId,
    file,
    family: "reliability",
    canonical_concept: ruleId.replace(/^rule-/, ""),
    severity_default: "error",
    confidence: "high",
    status: "active",
    ...overrides,
  };
}

function fixture(files, entries, catalogOverrides = {}) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "lean-rule-catalog-"));
  for (const [name, body] of Object.entries(files)) fs.writeFileSync(path.join(dir, name), body, "utf-8");
  if (entries !== null) {
    const catalog = { schema: "lean-rules-catalog.v1", engine: "lean-rules", entries, ...catalogOverrides };
    fs.writeFileSync(path.join(dir, CATALOG_FILE), JSON.stringify(catalog), "utf-8");
  }
  return dir;
}

function withFixture(files, entries, fn, catalogOverrides) {
  const dir = fixture(files, entries, catalogOverrides);
  try {
    return fn(checkRuleCatalog({ rulesDir: dir }));
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

test("shipped catalog covers exactly the rules lean-rules loads", () => {
  const res = checkRuleCatalog({ rulesDir });
  assert.deepEqual(res.errors, []);
  assert.equal(res.ok, true);
  const { ruleCount } = runScan({ rulesDir, targets: [clean], profile: "all" });
  assert.equal(res.ruleCount, ruleCount, "every loaded rule file must be cataloged");
  assert.equal(res.entryCount, ruleCount);
});

test("the catalog ships in the npm package next to the rules", () => {
  const pkg = JSON.parse(fs.readFileSync(path.join(here, "..", "package.json"), "utf-8"));
  assert.ok(pkg.files.includes("rules/"), "package.json files must include rules/");
  assert.ok(fs.existsSync(path.join(rulesDir, CATALOG_FILE)));
});

test("a consistent fixture passes", () => {
  withFixture({ "a.yml": RULE_YAML("rule-a") }, [entry("rule-a", "a.yml")], (res) => {
    assert.deepEqual(res.errors, []);
    assert.equal(res.ok, true);
  });
});

test("uncataloged YAML and orphan catalog entries fail closed", () => {
  withFixture({ "a.yml": RULE_YAML("rule-a") }, [entry("rule-gone", "gone.yml")], (res) => {
    assert.equal(res.ok, false);
    assert.ok(res.errors.includes("a.yml: rule 'rule-a' has no catalog entry"), res.errors.join("\n"));
    assert.ok(
      res.errors.includes("catalog entry 'rule-gone' has no rule YAML (expected rules/gone.yml)"),
      res.errors.join("\n"),
    );
  });
});

test("severity and file drift between YAML and catalog fail closed", () => {
  withFixture(
    { "a.yml": RULE_YAML("rule-a", "warning") },
    [entry("rule-a", "b.yml", { severity_default: "error" })],
    (res) => {
      assert.equal(res.ok, false);
      assert.ok(res.errors.some((e) => e.includes("severity_default 'error' != YAML severity 'warning'")));
      assert.ok(res.errors.some((e) => e.includes("names file 'b.yml', but the rule lives in 'a.yml'")));
    },
  );
});

test("YAML that lean-rules would silently skip is an error, not a dropped rule", () => {
  withFixture(
    {
      "lower.yml": RULE_YAML("rule-lower", "error", "lean"),
      "noid.yml": 'language: Lean\nseverity: error\nmessage: "x"\nrule:\n  regex: "x"\n',
      "norule.yml": 'id: rule-norule\nlanguage: Lean\nseverity: error\nmessage: "x"\n',
    },
    [entry("rule-lower", "lower.yml"), entry("rule-norule", "norule.yml")],
    (res) => {
      assert.equal(res.ok, false);
      assert.ok(res.errors.some((e) => e.startsWith("lower.yml: language must be exactly 'Lean'")));
      assert.ok(res.errors.some((e) => e.startsWith("noid.yml: missing 'id'")));
      assert.ok(res.errors.some((e) => e.startsWith("norule.yml: missing 'rule' map")));
    },
  );
});

test("catalog schema, enum, unknown-field and duplicate violations fail closed", () => {
  withFixture(
    { "a.yml": RULE_YAML("rule-a"), "b.yml": RULE_YAML("rule-b") },
    [
      entry("rule-a", "a.yml", { family: "vibes", extra: "x" }),
      entry("rule-a", "a.yml"),
      entry("rule-b", "b.yml", { canonical_concept: "a" }),
    ],
    (res) => {
      assert.equal(res.ok, false);
      assert.ok(res.errors.some((e) => e.includes("unknown field 'extra'")));
      assert.ok(res.errors.some((e) => e.includes("invalid family 'vibes'")));
      assert.ok(res.errors.includes("duplicate catalog rule_id 'rule-a'"));
      assert.ok(res.errors.some((e) => e.includes("share canonical_concept 'a'")));
    },
  );
  withFixture({ "a.yml": RULE_YAML("rule-a") }, [entry("rule-a", "a.yml")], (res) => {
    assert.ok(res.errors.includes("catalog schema must be 'lean-rules-catalog.v1', got 'v0'"));
  }, { schema: "v0" });
});

test("missing or malformed catalog fails closed", () => {
  withFixture({ "a.yml": RULE_YAML("rule-a") }, null, (res) => {
    assert.equal(res.ok, false);
    assert.ok(res.errors.includes(`${CATALOG_FILE}: catalog file is missing`));
  });
  const dir = fixture({ "a.yml": RULE_YAML("rule-a") }, null);
  try {
    fs.writeFileSync(path.join(dir, CATALOG_FILE), "{not json", "utf-8");
    const res = checkRuleCatalog({ rulesDir: dir });
    assert.equal(res.ok, false);
    assert.ok(res.errors.some((e) => e.startsWith(`${CATALOG_FILE}: invalid JSON`)));
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

test("CLI exit codes: 0 on the shipped corpus, 1 on drift, 2 on usage error", () => {
  assert.equal(spawnSync(process.execPath, [cliPath], { encoding: "utf-8" }).status, 0);
  const dir = fixture({ "a.yml": RULE_YAML("rule-a") }, []);
  try {
    const drift = spawnSync(process.execPath, [cliPath, `--rules=${dir}`], { encoding: "utf-8" });
    assert.equal(drift.status, 1);
    assert.match(drift.stderr, /rule 'rule-a' has no catalog entry/);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
  assert.equal(spawnSync(process.execPath, [cliPath, "--bogus"], { encoding: "utf-8" }).status, 2);
  assert.throws(() => parseCatalogArgs(["--rules"]), /missing value for --rules/);
});
