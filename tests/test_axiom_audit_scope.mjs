import { test } from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { McpServer } from "../src/index.ts";

test("source audit never claims transitive formal closure", async () => {
  process.env.LEAN_SKIP_LSP_FOR_TEST = "1";
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "axiom-audit-scope-"));
  const server = new McpServer(root);
  try {
    fs.writeFileSync(path.join(root, "Hidden.lean"), "axiom hidden : False\n");
    fs.writeFileSync(path.join(root, "Main.lean"), "import Hidden\ntheorem unsound : False := hidden\n");
    const result = JSON.parse(await server.executeTool("lean_axiom_audit", {
      targetPath: "Main.lean", format: "json",
    }));
    assert.equal(result.clean, true, "the selected file has no local axiom or sorry token");
    assert.equal(result.evidence_kind, "source-text-scan");
    assert.equal(result.transitive_axiom_closure_checked, false);
    assert.equal(result.gate_eligible, false);
    const markdown = await server.executeTool("lean_axiom_audit", { targetPath: "Main.lean" });
    assert.doesNotMatch(markdown, /Formally closed|zero custom kernel axioms/);
    assert.match(markdown, /lean_axiom_closure/);
    const full = JSON.parse(await server.executeTool("lean_axiom_audit", { targetPath: ".", format: "json" }));
    assert.equal(full.clean, false, "whole-tree scan must still detect the local custom axiom");
    assert.equal(full.custom_axioms.length, 1);
  } finally {
    server.dispose();
    fs.rmSync(root, { recursive: true, force: true });
  }
});
