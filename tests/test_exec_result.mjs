import assert from "node:assert/strict";
import { test, mock } from "node:test";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import cp from "node:child_process";
import { EventEmitter } from "node:events";
import { syncBuiltinESMExports } from "node:module";
import { McpServer, TOOL_DEFINITIONS } from "../src/index.ts";

const base = fs.mkdtempSync(path.join(os.tmpdir(), "lean-exec-result-"));
const root = path.join(base, "workspace");
const nested = path.join(root, "nested");
const modules = path.join(root, "modules");
const compiler = path.join(base, "toolchain", "bin", "lean");
for (const directory of [nested, modules, path.dirname(compiler)]) fs.mkdirSync(directory, { recursive: true });
fs.writeFileSync(path.join(nested, "lakefile.lean"), "import Lake\n");
fs.writeFileSync(compiler, "fixture", { mode: 0o755 });
process.env.LEAN_SHM_PATH = path.join(base, "snapshots.shm");
const context = { compilerPath: compiler, targetVersion: "4.35.0", moduleRoots: [modules] };
const sourceCalls = [];
const spawnedRoots = [];
mock.method(cp, "execFileSync", (_command, args, options) => {
  if (_command === "lake") {
    assert.deepEqual(args, ["env", "lean", "--stdin"]);
    spawnedRoots.push(options.cwd);
    return "nested Lake context";
  }
  if (args[0] === "--version") return "Lean (version 4.35.0, fixture)\n";
  if (args[0] === "--print-prefix") return path.dirname(path.dirname(compiler)) + "\n";
  sourceCalls.push(options.cwd);
  if (options.input === "FAIL") {
    const error = new Error("compiler exited 1");
    error.stdout = "Main.lean:1:0: error: mismatch";
    throw error;
  }
  if (options.input === "TIMEOUT") {
    const error = new Error("timed out");
    error.code = "ETIMEDOUT";
    throw error;
  }
  return options.input;
});
mock.method(cp, "spawn", (command, args, options) => {
  assert.equal(command, "lake");
  assert.deepEqual(args, ["env", "lean", "--stdin"]);
  spawnedRoots.push(options.cwd);
  const child = new EventEmitter();
  child.stdout = new EventEmitter();
  child.stderr = new EventEmitter();
  child.stdin = { write() {}, end() { queueMicrotask(() => {
    child.stdout.emit("data", "nested Lake context"); child.emit("close", 0, null);
  }); } };
  child.kill = () => true;
  return child;
});
syncBuiltinESMExports();
const server = new McpServer(root);
const call = (code, extra = {}) => server.handleMessage({
  jsonrpc: "2.0", id: 1, method: "tools/call",
  params: { name: "lean_exec", arguments: { code, context, ...extra } },
});

try {
  await test("compiler failure and timeout are error-flagged protocol results", async () => {
    for (const code of ["FAIL", "TIMEOUT"]) {
      const response = await call(code);
      assert.equal(response.result.isError, true);
      assert.match(response.result.content[0].text, /error: mismatch|timeout_expired/);
    }
  });
  await test("successful compiler output is never classified by its text", async () => {
    const response = await call("Error: user-printed text");
    assert.equal(response.result.isError, false);
    assert.equal(response.result.content[0].text, "Error: user-printed text");
  });
  await test("per-call nested project root reaches the compiler without rebinding server", async () => {
    await call("nested", { projectRoot: "nested" });
    await call("default");
    assert.deepEqual(sourceCalls.slice(-2), [nested, root]);
    assert.ok(TOOL_DEFINITIONS.find(t => t.name === "lean_exec").inputSchema.properties.projectRoot);
  });
  await test("project root rejects missing paths, files, traversal and symlink escape", async () => {
    const outside = path.join(base, "outside");
    fs.mkdirSync(outside);
    fs.symlinkSync(outside, path.join(root, "escape"), "dir");
    const before = sourceCalls.length;
    for (const projectRoot of ["missing", "nested/lakefile.lean", "../outside", "escape", 12]) {
      const response = await call("unexpected", { projectRoot });
      assert.equal(response.result.isError, true, String(projectRoot));
    }
    assert.equal(sourceCalls.length, before);
  });
  await test("direct executeTool callers retain diagnostic text compatibility", async () => {
    const result = await server.executeTool("lean_exec", { code: "FAIL", context });
    assert.match(result, /error: mismatch/);
  });
  await test("nested Lake root does not inherit a configured parent compiler context", async () => {
    const configured = new McpServer(root, context);
    try {
      const response = await configured.handleMessage({ jsonrpc: "2.0", id: 2, method: "tools/call",
        params: { name: "lean_exec", arguments: { code: "nested", projectRoot: "nested" } } });
      assert.equal(response.result.isError, false);
      assert.equal(response.result.content[0].text, "nested Lake context");
      assert.equal(spawnedRoots.at(-1), nested);
    } finally { configured.dispose(); }
  });
} finally {
  server.dispose();
  mock.restoreAll();
  syncBuiltinESMExports();
}
