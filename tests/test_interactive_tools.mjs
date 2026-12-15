// tests/test_interactive_tools.mjs
// Process-boundary tests for code actions, widget RPC, and Hammer premise calls.
import assert from "node:assert/strict";
import { test, mock } from "node:test";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import * as http from "node:http";
import cp from "node:child_process";
import { syncBuiltinESMExports } from "node:module";
import { McpServer } from "../src/index.ts";
import { makeFakeLsp } from "./nav_fake_lsp.mjs";

const base = fs.mkdtempSync(path.join(os.tmpdir(), "interactive-tools-"));
const prevShm = process.env.LEAN_SHM_PATH;
const prevDirect = process.env.LEAN_SERVE_DIRECT;
const prevHammer = process.env.LEAN_HAMMER_URL;
process.env.LEAN_SHM_PATH = path.join(base, "snap.shm");
process.env.LEAN_SERVE_DIRECT = "1";
delete process.env.LEAN_NAV_REQUIRE_EXACT;

const log = { requests: [] };
const behavior = {};
mock.method(cp, "execFileSync", () => "Lean (version 4.35.0, fixture)");
mock.method(cp, "execSync", () => "");
mock.method(cp, "spawn", makeFakeLsp(log, behavior));
syncBuiltinESMExports();

const root = path.join(base, "proj");
fs.mkdirSync(root, { recursive: true });
fs.writeFileSync(path.join(root, "lakefile.toml"), "");
fs.writeFileSync(path.join(root, "A.lean"), "import B\ntheorem t : True := by\n  trivial\n");
fs.mkdirSync(path.join(base, "bin"), { recursive: true });
const lean = path.join(base, "bin", "lean");
fs.writeFileSync(lean, "fixture", { mode: 0o755 });
const mods = path.join(base, "mods");
fs.mkdirSync(mods, { recursive: true });
const ctx = { compilerPath: lean, targetVersion: "4.35.0", moduleRoots: [mods] };
const server = new McpServer(root, ctx);
const manager = server.getLakeManager();

function lastRequest(method) {
  return [...log.requests].reverse().find((r) => r.method === method);
}

try {
  await test("lean_code_actions resolves Try This edits without applying them", async () => {
    behavior["textDocument/codeAction"] = () => [{
      title: "Try this: simp only [zero_add]",
      kind: "quickfix",
      isPreferred: true,
    }];
    behavior["codeAction/resolve"] = (action) => ({
      ...action,
      edit: {
        documentChanges: [{
          textDocument: { uri: "file:///A.lean", version: 1 },
          edits: [{
            range: { start: { line: 1, character: 2 }, end: { line: 1, character: 7 } },
            newText: "simp only [zero_add]",
          }],
        }],
      },
    });
    try {
      const out = JSON.parse(await server.executeTool("lean_code_actions", {
        filePath: "A.lean", line: 2,
      }));
      assert.equal(out.actions.length, 1);
      assert.equal(out.actions[0].title, "Try this: simp only [zero_add]");
      assert.equal(out.actions[0].is_preferred, true);
      assert.deepEqual(out.actions[0].edits, [{
        uri: "file:///A.lean",
        new_text: "simp only [zero_add]",
        start_line: 2,
        start_column: 3,
        end_line: 2,
        end_column: 8,
      }]);
      assert.equal(lastRequest("textDocument/codeAction").params.context.diagnostics.length, 0);
    } finally {
      delete behavior["textDocument/codeAction"];
      delete behavior["codeAction/resolve"];
    }
  });

  await test("lean_get_widgets and lean_get_widget_source use Lean RPC", async () => {
    behavior["$/lean/rpc/connect"] = () => ({ sessionId: "42" });
    behavior["$/lean/rpc/call"] = (params) => {
      if (params.method === "Lean.Widget.getWidgets") {
        return { widgets: [{ id: "ProofWidgets.HtmlDisplayPanel", javascriptHash: "15661785739548337049", props: {} }] };
      }
      if (params.method === "Lean.Widget.getWidgetSource") {
        return { sourcetext: "export default () => 'widget';" };
      }
      return {};
    };
    try {
      const widgets = JSON.parse(await server.executeTool("lean_get_widgets", {
        filePath: "A.lean", line: 2, col: 3,
      }));
      assert.equal(widgets.widgets[0].id, "ProofWidgets.HtmlDisplayPanel");
      assert.equal(widgets.widgets[0].javascriptHash, "15661785739548337049");
      const rpc = lastRequest("$/lean/rpc/call");
      assert.equal(rpc.params.sessionId, "42");
      assert.equal(rpc.params.method, "Lean.Widget.getWidgets");
      assert.deepEqual(rpc.params.position, { line: 1, character: 2 });
      assert.deepEqual(rpc.params.params, { line: 1, character: 2 });

      const source = JSON.parse(await server.executeTool("lean_get_widget_source", {
        filePath: "A.lean", javascriptHash: "15661785739548337049",
      }));
      assert.equal(source.source, "export default () => 'widget';");
      const sourceCall = lastRequest("$/lean/rpc/call");
      assert.equal(sourceCall.params.params.hash, "15661785739548337049");
      assert.equal(sourceCall.params.params.pos.line, 0);
    } finally {
      delete behavior["$/lean/rpc/connect"];
      delete behavior["$/lean/rpc/call"];
    }
  });

  await test("lean_hammer_premise posts the first goal to a configured server", async () => {
    const received = [];
    const httpServer = http.createServer((req, res) => {
      let body = "";
      req.on("data", (chunk) => { body += chunk; });
      req.on("end", () => {
        received.push({ method: req.method, url: req.url, body: JSON.parse(body) });
        res.writeHead(200, { "content-type": "application/json" });
        res.end(JSON.stringify(["Nat.add_comm", "Nat.add_assoc"]));
      });
    });
    await new Promise((resolve) => httpServer.listen(0, "127.0.0.1", resolve));
    const address = httpServer.address();
    process.env.LEAN_HAMMER_URL = `http://127.0.0.1:${address.port}`;
    const originalGetGoal = manager.getGoal.bind(manager);
    manager.getGoal = async () => "```lean\nn : Nat\n|- n + 0 = n\n```";
    try {
      const premises = JSON.parse(await server.executeTool("lean_hammer_premise", {
        filePath: "A.lean", line: 2, col: 3, numResults: 7,
      }));
      assert.deepEqual(premises, ["Nat.add_comm", "Nat.add_assoc"]);
      assert.equal(received.length, 1);
      assert.equal(received[0].method, "POST");
      assert.equal(received[0].url, "/retrieve");
      assert.equal(received[0].body.k, 7);
      assert.match(received[0].body.state, /n \+ 0 = n/);
    } finally {
      manager.getGoal = originalGetGoal;
      await new Promise((resolve) => httpServer.close(resolve));
      if (prevHammer === undefined) delete process.env.LEAN_HAMMER_URL;
      else process.env.LEAN_HAMMER_URL = prevHammer;
    }
  });
} finally {
  server.dispose();
  mock.restoreAll();
  syncBuiltinESMExports();
  if (prevShm === undefined) delete process.env.LEAN_SHM_PATH; else process.env.LEAN_SHM_PATH = prevShm;
  if (prevDirect === undefined) delete process.env.LEAN_SERVE_DIRECT; else process.env.LEAN_SERVE_DIRECT = prevDirect;
  fs.rmSync(base, { recursive: true, force: true });
}