// Regression: root-only worker/prefix reuse survived compiler pin changes.
// All external process operations are doubled; no real LSP or compiler runs.
import assert from "node:assert/strict";
import { test, mock } from "node:test";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import cp from "node:child_process";
import { syncBuiltinESMExports } from "node:module";
import { EventEmitter } from "node:events";
import { PassThrough } from "node:stream";
import { FileWorkerManager, LakeBuildGuard, LeanSysrootBridge, McpServer, resolveLeanAnalyzerBin } from "../src/index.ts";
import { resolveProjectRoot, planLeanInvocation } from "../src/project_root.ts";

const base = fs.mkdtempSync(path.join(fs.realpathSync(os.tmpdir()), "lean-environment-"));
const previousEnv = { ...process.env };
process.env.LEAN_SHM_PATH = path.join(base, "snapshots.shm");
process.env.LEAN_SERVE_DIRECT = "1";
delete process.env.LEAN_ANALYZER_LSP;
delete process.env.LEAN_WARM_FILES;
const managers = [];
function project(name, pin = "leanprover/lean4:v4.35.0") {
  const root = path.join(base, name);
  fs.mkdirSync(root, { recursive: true });
  fs.writeFileSync(path.join(root, "lean-toolchain"), pin + "\n");
  return root;
}
function manager(root) {
  const value = new FileWorkerManager(root);
  managers.push(value);
  return value;
}
function child() {
  const value = new EventEmitter();
  value.stdout = new PassThrough();
  value.stdin = new PassThrough();
  value.exitCode = null;
  value.kill = mock.fn(() => true); // Exit can arrive AFTER replacement.
  const send = (msg) => {
    const body = JSON.stringify(msg);
    value.stdout.write(`Content-Length: ${Buffer.byteLength(body)}\r\n\r\n${body}`);
  };
  value.stdin.on("data", (bytes) => {
    const msg = JSON.parse(bytes.toString().split("\r\n\r\n")[1]);
    if (msg.id !== undefined) send({ jsonrpc: "2.0", id: msg.id, result: {} });
  });
  return { value, send };
}

try {
  await test("native analyzer lookup respects Cargo home and explicit overrides", () => {
    const originalBin = process.env.LEAN_ANALYZER_BIN;
    const originalCargo = process.env.CARGO_HOME;
    const cargoHome = path.join(base, "cargo");
    const filename = process.platform === "win32" ? "lean-analyzer.exe" : "lean-analyzer";
    const installed = path.join(cargoHome, "bin", filename);
    fs.mkdirSync(path.dirname(installed), { recursive: true });
    fs.writeFileSync(installed, "fixture");
    try {
      delete process.env.LEAN_ANALYZER_BIN;
      process.env.CARGO_HOME = cargoHome;
      if (process.platform === "linux" && process.arch === "x64") {
        assert.equal(resolveLeanAnalyzerBin(), path.resolve(import.meta.dirname, "../bin", filename));
      } else {
        assert.equal(resolveLeanAnalyzerBin(), installed);
      }
      assert.equal(resolveLeanAnalyzerBin(installed), installed);
    } finally {
      if (originalBin === undefined) delete process.env.LEAN_ANALYZER_BIN;
      else process.env.LEAN_ANALYZER_BIN = originalBin;
      if (originalCargo === undefined) delete process.env.CARGO_HOME;
      else process.env.CARGO_HOME = originalCargo;
    }
  });

  await test("nested toolchain boundary resolves consistently without an outer Lake environment", () => {
    const outer = project("outer");
    fs.writeFileSync(path.join(outer, "lakefile.toml"), 'name = "outer"\n');
    const nested = project("outer/nested", "leanprover/lean4:v4.36.0-rc1");
    const deep = path.join(nested, "deep");
    fs.mkdirSync(deep);
    const resolved = resolveProjectRoot(deep, {});
    const workerRoot = manager(outer).findLeanRoot(path.join(deep, "Main.lean"));
    assert.equal(resolved.root, nested);
    assert.equal(workerRoot, resolved.root);
    assert.equal(planLeanInvocation(resolved.root, ["--stdin"]).via, "bare");
    assert.equal(resolveProjectRoot(deep, { LEAN_PROJECT_ROOT: outer }).root, outer);
  });

  await test("a worker uses analyzer mode for active or unverified global locks", async () => {
    const root = project("global-build-lock");
    fs.writeFileSync(path.join(root, "lakefile.toml"), 'name = "lock_fixture"\n');
    const lockPath = path.join(root, "workspace.lock");
    const analyzer = path.join(root, "lean-analyzer");
    fs.writeFileSync(analyzer, "fixture", { mode: 0o755 });
    const previousAnalyzer = process.env.LEAN_ANALYZER_BIN;
    process.env.LEAN_ANALYZER_BIN = analyzer;
    const commands = [];
    mock.method(LakeBuildGuard, "getGlobalWorkspaceLockPaths", () => [lockPath]);
    const deadPid = 0x7fffffff;
    const realKill = process.kill.bind(process);
    mock.method(process, "kill", (pid, signal) => {
      if (pid === deadPid && signal === 0) throw Object.assign(new Error("No such process"), { code: "ESRCH" });
      return realKill(pid, signal);
    });
    mock.method(cp, "spawn", (command) => {
      commands.push(command);
      return child().value;
    });
    syncBuiltinESMExports();
    try {
      const workers = manager(root);
      fs.writeFileSync(lockPath, JSON.stringify({ pid: deadPid }));
      assert.equal(LakeBuildGuard.inspectGlobalBuildActivity(), undefined);
      const unlocked = await workers.ensureSession(root);
      fs.writeFileSync(lockPath, "{");
      assert.equal(LakeBuildGuard.inspectGlobalBuildActivity()?.isLocked, true);
      const unknown = await workers.ensureSession(root);
      fs.writeFileSync(lockPath, JSON.stringify({ pid: process.pid }));
      const locked = await workers.ensureSession(root);
      assert.notEqual(unknown, unlocked);
      assert.equal(locked, unknown);
      assert.deepEqual(commands, ["lake", analyzer]);
    } finally {
      if (previousAnalyzer === undefined) delete process.env.LEAN_ANALYZER_BIN;
      else process.env.LEAN_ANALYZER_BIN = previousAnalyzer;
      mock.restoreAll(); syncBuiltinESMExports();
    }
  });

  await test("session pin A/B/A and late exit do not reuse or remove another environment", async () => {
    const root = project("sessions");
    fs.writeFileSync(path.join(root, "lakefile.toml"), 'name = "sessions"\n');
    const spawned = [];
    mock.method(cp, "spawn", (command, args, options) => {
      const fake = child();
      spawned.push({ ...fake, command, args, options });
      return fake.value;
    });
    syncBuiltinESMExports();
    const workers = manager(root);
    const a = await workers.ensureSession(root);
    assert.equal(await workers.ensureSession(root), a, "same environment reuses the session");
    a.diagnostics.set("file:///old.lean", { version: 1, diags: [{ message: "old" }] });
    fs.writeFileSync(path.join(root, "lean-toolchain"), "leanprover/lean4:v4.36.0-rc1\n");
    const b = await workers.ensureSession(root);
    assert.notEqual(b, a, "pin content, not just root, identifies a worker");
    assert.equal(b.diagnostics.size, 0);
    spawned[0].value.emit("exit", 0);
    assert.equal(workers.sessions.get(root), b, "late A exit must not delete B");
    spawned[0].send({ method: "textDocument/publishDiagnostics", params: { uri: "file:///old.lean", diagnostics: [{ message: "late" }] } });
    assert.equal(b.diagnostics.size, 0, "late A findings cannot enter B");
    fs.writeFileSync(path.join(root, "lean-toolchain"), "leanprover/lean4:v4.35.0\n");
    const nextA = await workers.ensureSession(root);
    assert.notEqual(nextA, a);
    assert.notEqual(nextA, b);
    assert.equal(spawned.length, 3);
    assert.equal(spawned[0].value.kill.mock.callCount(), 1);
    assert.match(workers.serverStatus(), /environment:/, "status exposes environment identity");
    mock.restoreAll(); syncBuiltinESMExports();
  });

  await test("same-path native analyzer replacement invalidates the live worker", async () => {
    const root = project("native-analyzer");
    const binary = path.join(root, "lean-analyzer");
    fs.writeFileSync(binary, "old", { mode: 0o755 });
    fs.utimesSync(binary, 1_700_000_000, 1_700_000_000);
    const previousAnalyzer = process.env.LEAN_ANALYZER_BIN;
    process.env.LEAN_ANALYZER_BIN = binary;
    process.env.LEAN_ANALYZER_LSP = "1";
    const spawned = [];
    mock.method(cp, "spawn", (command, args) => {
      const fake = child();
      spawned.push({ ...fake, command, args });
      return fake.value;
    });
    syncBuiltinESMExports();
    try {
      const workers = manager(root);
      const first = await workers.ensureSession(root);
      assert.equal(await workers.ensureSession(root), first);
      assert.equal(spawned.length, 1);
      assert.equal(spawned[0].command, binary);
      assert.deepEqual(spawned[0].args, ["lsp", "--mode=auto"]);
      const old = fs.statSync(binary);
      const replacement = binary + ".next";
      fs.writeFileSync(replacement, "new", { mode: 0o755 });
      fs.utimesSync(replacement, old.atime, old.mtime);
      fs.renameSync(replacement, binary);
      const replacementStat = fs.statSync(binary);
      assert.equal(replacementStat.size, old.size);
      assert.equal(replacementStat.mtimeMs, old.mtimeMs);
      const fresh = await workers.ensureSession(root);
      assert.notEqual(fresh, first, "same path must not hide a replacement");
      assert.equal(await workers.ensureSession(root), fresh);
      assert.equal(spawned.length, 2);
      assert.equal(spawned[0].value.kill.mock.callCount(), 1);
      spawned[0].value.emit("exit", 0);
      assert.equal(workers.sessions.get(root), fresh);
    } finally {
      if (previousAnalyzer === undefined) delete process.env.LEAN_ANALYZER_BIN;
      else process.env.LEAN_ANALYZER_BIN = previousAnalyzer;
      delete process.env.LEAN_ANALYZER_LSP;
      mock.restoreAll(); syncBuiltinESMExports();
    }
  });

  await test("resync caller namespaces explicit compiler and module-root changes, and missing admission is unavailable", async () => {
    const root = path.join(base, "context-session");
    fs.mkdirSync(root);
    const file = path.join(root, "Main.lean");
    fs.writeFileSync(file, "#check Nat\n");
    const contexts = ["4.35.0", "4.36.0-rc1"].map((targetVersion) => {
      const dir = path.join(base, targetVersion);
      fs.mkdirSync(dir, { recursive: true });
      const compilerPath = path.join(dir, "lean");
      fs.writeFileSync(compilerPath, "fixture", { mode: 0o755 });
      return { compilerPath, targetVersion, moduleRoots: [root] };
    });
    const spawned = [];
    mock.method(cp, "spawn", (command, args, options) => {
      const fake = child(); spawned.push({ ...fake, command, args, options }); return fake.value;
    });
    mock.method(cp, "execFileSync", (command, args) => {
      assert.deepEqual(args, ["--version"]);
      const context = contexts.find((entry) => entry.compilerPath === command);
      assert.ok(context); return `Lean (version ${context.targetVersion}, fixture)`;
    });
    mock.method(cp, "execSync", () => ""); // Existing process-table build-lock probe.
    syncBuiltinESMExports();
    const workers = manager(root);
    await assert.rejects(workers.resyncFile(file), /environment_unavailable.*standalone/);
    assert.equal(spawned.length, 0, "missing context never starts the global compiler");
    const fingerprints = [];
    for (const context of [contexts[0], contexts[1], contexts[0]]) {
      workers.setLeanContext(context);
      assert.match(await workers.resyncFile(file), /fresh didOpen/);
      const current = workers.sessions.get(root);
      fingerprints.push(current.environmentFingerprint);
      assert.equal(current.openFiles.size, 1);
      assert.equal(spawned.at(-1).command, context.compilerPath);
      assert.deepEqual(spawned.at(-1).args, ["--server"]);
      assert.equal(spawned.at(-1).options.env.LEAN_PATH, root);
    }
    assert.notEqual(fingerprints[0], fingerprints[1]);
    assert.equal(fingerprints[0], fingerprints[2], "descriptor identity is stable for A/B/A");
    const prior = workers.sessions.get(root);
    workers.setLeanContext({ ...contexts[0], moduleRoots: [] });
    await workers.resyncFile(file);
    assert.notEqual(workers.sessions.get(root), prior, "module admission changes replace worker");
    assert.equal(spawned.at(-1).options.env.LEAN_PATH, "");
    fs.mkdirSync(path.join(root, ".lake", "build"), { recursive: true });
    fs.writeFileSync(path.join(root, ".lake", "build", ".lake.lock"), "fixture");
    assert.match(await workers.resyncFile(file), /suspended during active Lake build/);
    assert.equal(spawned.length, 4, "build gate cannot be bypassed by context");
    fs.unlinkSync(path.join(root, ".lake", "build", ".lake.lock"));
    fs.writeFileSync(path.join(root, "lake.lock"), "fixture");
    await assert.rejects(workers.resyncFile(file), /environment_unavailable.*(analyzer|locked)/);
    assert.equal(spawned.length, 4, "producer lock detection also refuses uncertified context");
    mock.restoreAll(); syncBuiltinESMExports();
  });

  await test("FFI caller probes each project cwd and never caches a foreign sysroot", async () => {
    const a = project("prefix-a");
    const b = project("prefix-b", "leanprover/lean4:v4.36.0-rc1");
    const prefixA = path.join(base, "sysroot-a");
    const prefixB = path.join(base, "sysroot-b");
    for (const prefix of [prefixA, prefixB]) {
      fs.mkdirSync(path.join(prefix, "include", "lean"), { recursive: true });
      fs.writeFileSync(path.join(prefix, "include", "lean", "lean.h"), "/* fixture */\n");
    }
    const probes = [];
    const prefixFor = (cwd) => cwd === a ? prefixA : cwd === b ? prefixB : null;
    mock.method(cp, "execFileSync", (command, args, options) => {
      assert.equal(command, "lean");
      assert.deepEqual(args, ["--print-prefix"]);
      assert.ok(options.timeout > 0 && options.timeout <= 5000);
      probes.push(options.cwd);
      const prefix = prefixFor(options.cwd);
      if (!prefix) throw new Error("unavailable");
      return prefix + "\n";
    });
    // Pre-fix shell seam is doubled too: red must not spawn the host's Lean.
    mock.method(cp, "execSync", (_command, options) => prefixFor(options?.cwd) || prefixA);
    syncBuiltinESMExports();
    const servers = [new McpServer(a), new McpServer(b), new McpServer(a)];
    try {
      for (const [index, server] of servers.entries()) {
        const flags = await server.executeTool("lean_ffi", { action: "sysroot" });
        const expected = index === 1 ? prefixB : prefixA;
        const foreign = index === 1 ? prefixA : prefixB;
        assert.ok(flags.includes(`-I${expected}/include`), flags);
        assert.ok(!flags.includes(foreign), "no foreign target headers");
      }
      assert.deepEqual(probes, [a, b, a]);
      assert.deepEqual(LeanSysrootBridge.getIncludeFlags(), [], "missing root never probes the global default");
      const unavailable = LeanSysrootBridge.inspectFFI(path.join(base, "missing"));
      assert.match(unavailable, /unavailable/i);
    } finally {
      for (const server of servers) server.dispose();
      mock.restoreAll(); syncBuiltinESMExports();
    }
  });

  await test("ensureSession fails closed when leanContext is paired with LEAN_ANALYZER_LSP=1", async () => {
    const root = project("context-plus-analyzer-lsp");
    const compilerDir = path.join(base, "explicit-lean-bin");
    fs.mkdirSync(compilerDir, { recursive: true });
    const compilerPath = path.join(compilerDir, "lean");
    fs.writeFileSync(compilerPath, "fixture", { mode: 0o755 });
    const analyzerBin = path.join(base, "mock-analyzer-bin");
    fs.writeFileSync(analyzerBin, "fixture", { mode: 0o755 });

    const prevAnalyzer = process.env.LEAN_ANALYZER_BIN;
    const prevLsp = process.env.LEAN_ANALYZER_LSP;
    process.env.LEAN_ANALYZER_BIN = analyzerBin;
    process.env.LEAN_ANALYZER_LSP = "1";
    try {
      const workers = manager(root);
      workers.setLeanContext({ compilerPath, targetVersion: "4.35.0", moduleRoots: [root] });
      await assert.rejects(
        workers.ensureSession(root),
        /environment_unavailable: analyzer mode cannot certify the admitted exact compiler/,
      );
    } finally {
      if (prevAnalyzer === undefined) delete process.env.LEAN_ANALYZER_BIN;
      else process.env.LEAN_ANALYZER_BIN = prevAnalyzer;
      if (prevLsp === undefined) delete process.env.LEAN_ANALYZER_LSP;
      else process.env.LEAN_ANALYZER_LSP = prevLsp;
    }
  });
} finally {
  for (const value of managers) value.dispose();
  mock.restoreAll(); syncBuiltinESMExports();
  for (const key of Object.keys(process.env)) if (!(key in previousEnv)) delete process.env[key];
  Object.assign(process.env, previousEnv);
  fs.rmSync(base, { recursive: true, force: true });
}
