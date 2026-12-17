// tests/test_build_tool.mjs
// Guarded lake clean/cache/build sequencing and buildProject status tests.
import assert from "node:assert/strict";
import { test } from "node:test";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { McpServer } from "../src/index.ts";
import { runLakeBuild } from "../src/build.ts";

const base = fs.mkdtempSync(path.join(os.tmpdir(), "lean-build-tool-"));
const bin = path.join(base, "bin");
fs.mkdirSync(bin, { recursive: true });
const lake = path.join(bin, "lake");
fs.writeFileSync(lake, `#!/bin/sh
printf '<%s>' "$@"
printf '%s\\n' "$*" >> "$LAKE_LOG"
exit \${LAKE_EXIT:-0}
`, { mode: 0o755 });
const env = {
  PATH: `${bin}${path.delimiter}${process.env.PATH ?? ""}`,
  LAKE_LOG: path.join(base, "lake.log"),
};

try {
  await test("runLakeBuild runs clean, cache, and build in order", async () => {
    fs.writeFileSync(env.LAKE_LOG, "");
    const result = await runLakeBuild({
      cwd: base,
      clean: true,
      fetchCache: true,
      timeoutMs: 5_000,
      env,
    });
    assert.deepEqual(result.commands, [["clean"], ["exe", "cache", "get"], ["build"]]);
    assert.equal(result.exitCode, 0);
    assert.equal(result.timedOut, false);
    assert.deepEqual(fs.readFileSync(env.LAKE_LOG, "utf8").trim().split("\n"), [
      "clean",
      "exe cache get",
      "build",
    ]);
  });

  await test("runLakeBuild stops at the first failing step", async () => {
    const result = await runLakeBuild({
      cwd: base,
      clean: true,
      fetchCache: true,
      timeoutMs: 5_000,
      env: { ...env, LAKE_EXIT: "1" },
    });
    assert.deepEqual(result.commands, [["clean"]]);
    assert.equal(result.exitCode, 1);
  });

  await test("buildProject reports success and refreshes the worker", async () => {
    const server = new McpServer(base);
    const manager = server.getLakeManager();
    try {
      const out = JSON.parse(await manager.buildProject({}, {
        guard: () => ({ isLocked: false, source: "none" }),
        run: async () => ({
          commands: [["build"]],
          exitCode: 0,
          output: "Build completed successfully",
          durationMs: 12,
          timedOut: false,
        }),
      }));
      assert.equal(out.status, "success");
      assert.equal(out.exitCode, 0);
      assert.equal(out.durationMs, 12);
      assert.deepEqual(out.commands, [["build"]]);
      assert.match(out.output, /Build completed/);
    } finally {
      server.dispose();
    }
  });

  await test("buildProject refuses to race an active build", async () => {
    const server = new McpServer(base);
    const manager = server.getLakeManager();
    let called = false;
    try {
      const out = JSON.parse(await manager.buildProject({}, {
        guard: () => ({ isLocked: true, source: "lockfile", pid: 123, detail: "active build" }),
        run: async () => {
          called = true;
          throw new Error("must not run");
        },
      }));
      assert.equal(out.status, "busy");
      assert.equal(out.pid, 123);
      assert.equal(out.reason, "active build");
      assert.equal(called, false);
    } finally {
      server.dispose();
    }
  });
} finally {
  fs.rmSync(base, { recursive: true, force: true });
}