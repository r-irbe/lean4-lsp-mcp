import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { runScan } from "../bin/lean-rules.js";
import { findConfig } from "../bin/lean-architecture.mjs";

test("findConfig stops at a .git repository boundary instead of leaking enclosing configs", () => {
  const outer = fs.mkdtempSync(path.join(os.tmpdir(), "arch-git-boundary-"));
  try {
    fs.writeFileSync(path.join(outer, "lean-project.toml"), '[rules]\nprofile = "kernel"\n');
    const inner = path.join(outer, "nested-repo");
    const sub = path.join(inner, "src");
    fs.mkdirSync(path.join(inner, ".git"), { recursive: true });
    fs.mkdirSync(sub, { recursive: true });
    assert.equal(findConfig(sub), null);

    const innerCfg = path.join(inner, "lean-project.toml");
    fs.writeFileSync(innerCfg, '[rules]\nprofile = "default"\n');
    assert.equal(findConfig(sub), innerCfg);
  } finally {
    fs.rmSync(outer, { recursive: true, force: true });
  }
});

test("config-driven tier, monolith and float checks (no comment markers needed)", () => {
  const d = fs.mkdtempSync(path.join(os.tmpdir(), "arch-"));
  fs.writeFileSync(path.join(d, "lean-project.toml"), `
[workspace]
packages_dir = "packages"
[architecture]
monolith_module = "Mono"
forbid_monolith_in_subpackages = true
[architecture.tiers]
tier_0 = ["Base"]
tier_1 = ["Top"]
[numeric_discipline]
forbid_float_types = ["Float"]
severity = "warning"
scope = "subpackages"
`);
  const f = path.join(d, "packages", "Base");
  fs.mkdirSync(f, { recursive: true });
  fs.writeFileSync(path.join(f, "A.lean"), "import Mono\nimport Top.X\ndef x : Float := 1.0\n");
  const r = runScan({ rulesDirs: [], targets: [d] });
  const ids = r.findings.map((x) => x.ruleId);
  for (const id of ["arch-subpackage-no-monolith-import", "arch-tier-backward-dependency", "arch-numeric-discipline"])
    assert.ok(ids.includes(id), id);
});
