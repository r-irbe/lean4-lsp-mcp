// src/build.ts
// Guarded, bounded `lake` command execution for the lean_build tool.

import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { spawn } from "node:child_process";

export interface LakeBuildResult {
  /** Arguments passed to `lake`, in execution order (toolchain prefix omitted). */
  commands: string[][];
  exitCode: number;
  output: string;
  durationMs: number;
  timedOut: boolean;
}

export interface HostMemoryStatus {
  memAvailableGb: number;
  reservedRamGb: number;
  effectiveFreeGb: number;
  memFloorGb?: number;
  memResumeGb?: number;
  pressure: boolean;
  admitted: boolean;
  waitedMs: number;
  reason?: string;
}

export interface BuildLockHandle {
  lockPaths: string[];
  release(): void;
}

const DEFAULT_GATE_DIR =
  process.platform === "linux" && fs.existsSync("/dev/shm")
    ? "/dev/shm/host_resource_gate"
    : undefined;

function readReservedRamGb(gateDir?: string): { reservedRamGb: number; pressure: boolean } {
  if (!gateDir) return { reservedRamGb: 0, pressure: false };
  let pressure = false;
  try {
    const state = JSON.parse(fs.readFileSync(path.join(gateDir, "state.json"), "utf8")) as { pressure?: unknown };
    pressure = Boolean(state.pressure);
  } catch {
    // Missing state file means no recorded pressure
  }
  const leasesDir = path.join(gateDir, "leases");
  let entries: string[] = [];
  try {
    entries = fs.readdirSync(leasesDir);
  } catch {
    return { reservedRamGb: 0, pressure };
  }
  const now = Date.now();
  let reservedRamGb = 0;
  for (const entry of entries) {
    if (!entry.endsWith(".json")) continue;
    try {
      const rec = JSON.parse(fs.readFileSync(path.join(leasesDir, entry), "utf8")) as {
        schema?: unknown;
        expiresAtMs?: unknown;
        cost?: { ramGb?: unknown };
      };
      if (rec.schema !== "host-resource-lease/1") continue;
      if (typeof rec.expiresAtMs === "number" && now >= rec.expiresAtMs) continue;
      if (typeof rec.cost?.ramGb === "number" && Number.isFinite(rec.cost.ramGb) && rec.cost.ramGb > 0) {
        reservedRamGb += rec.cost.ramGb;
      }
    } catch {
      // Ignore unreadable lease entry
    }
  }
  return { reservedRamGb, pressure };
}

function readAvailableMemoryGb(): number {
  if (process.platform === "linux") {
    try {
      const meminfo = fs.readFileSync("/proc/meminfo", "utf8");
      const match = /MemAvailable:\s+(\d+)\s+kB/.exec(meminfo);
      if (match) return Number(match[1]) / (1024 * 1024);
    } catch {
      // Fall back to os.freemem
    }
  }
  return os.freemem() / (1024 * 1024 * 1024);
}

/** Check host RAM headroom against optional floor/resume thresholds and shared host-resource-lease/1 reservations. */
export function readHostMemoryStatus(options?: {
  memFloorGb?: number;
  memResumeGb?: number;
  gateDir?: string;
  readAvailGb?: () => number;
}): HostMemoryStatus {
  const envFloorRaw = process.env.HOST_RESOURCE_MEM_FLOOR_GB;
  const envFloor = envFloorRaw !== undefined ? Number(envFloorRaw) : undefined;
  const memFloorGb = options?.memFloorGb ?? (envFloor !== undefined && Number.isFinite(envFloor) && envFloor >= 0 ? envFloor : undefined);
  const envResumeRaw = process.env.HOST_RESOURCE_MEM_RESUME_GB;
  const envResume = envResumeRaw !== undefined ? Number(envResumeRaw) : undefined;
  const memResumeGb =
    options?.memResumeGb ??
    (envResume !== undefined && Number.isFinite(envResume) && envResume >= 0
      ? envResume
      : memFloorGb !== undefined
        ? memFloorGb
        : undefined);
  const gateDir = options?.gateDir ?? process.env.HOST_RESOURCE_GATE_DIR ?? DEFAULT_GATE_DIR;
  const memAvailableGb = (options?.readAvailGb ?? readAvailableMemoryGb)();
  const { reservedRamGb, pressure } = readReservedRamGb(gateDir);
  const effectiveFreeGb = memAvailableGb - reservedRamGb;
  if (memFloorGb === undefined) {
    return { memAvailableGb, reservedRamGb, effectiveFreeGb, pressure, admitted: true, waitedMs: 0 };
  }
  const threshold = pressure && memResumeGb !== undefined ? Math.max(memFloorGb, memResumeGb) : memFloorGb;
  if (effectiveFreeGb < threshold) {
    return {
      memAvailableGb,
      reservedRamGb,
      effectiveFreeGb,
      memFloorGb,
      memResumeGb,
      pressure: true,
      admitted: false,
      waitedMs: 0,
      reason: `effective free ${effectiveFreeGb.toFixed(1)} GiB < ${pressure ? "resume" : "floor"} ${threshold} GiB (avail=${memAvailableGb.toFixed(1)}, reserved=${reservedRamGb.toFixed(1)})`,
    };
  }
  return {
    memAvailableGb,
    reservedRamGb,
    effectiveFreeGb,
    memFloorGb,
    memResumeGb,
    pressure: false,
    admitted: true,
    waitedMs: 0,
  };
}

export async function waitForHostMemory(options?: {
  memFloorGb?: number;
  memResumeGb?: number;
  gateDir?: string;
  waitMs?: number;
  pollIntervalMs?: number;
  readAvailGb?: () => number;
}): Promise<HostMemoryStatus> {
  const start = Date.now();
  const waitMs = options?.waitMs ?? Math.max(0, Number(process.env.LEAN_BUILD_WAIT_MS ?? 0) || 0);
  const pollMs = Math.max(25, options?.pollIntervalMs ?? 500);
  for (;;) {
    const status = readHostMemoryStatus(options);
    const waitedMs = Math.max(0, Date.now() - start);
    if (status.admitted || waitMs <= 0 || waitedMs >= waitMs) {
      return { ...status, waitedMs };
    }
    await new Promise<void>((resolve) => {
      const t = setTimeout(resolve, pollMs);
      t.unref?.();
    });
  }
}

/** Acquire local and (on Linux) global workspace build lockfiles for the duration of a build. */
export function acquireBuildLock(leanRoot: string, options?: { lane?: string; globalLockPath?: string }): BuildLockHandle {
  const acquired: string[] = [];
  const meta = JSON.stringify({
    pid: process.pid,
    lane: options?.lane ?? "lean4-lsp-mcp:lean_build",
    target: leanRoot,
    timestamp: new Date().toISOString(),
  });
  const targets: string[] = [path.join(leanRoot, ".lake", "build", ".lake.lock")];
  const globalPath =
    options?.globalLockPath ??
    (process.platform === "linux" && fs.existsSync("/dev/shm")
      ? "/dev/shm/lean_global_workspace.lock"
      : undefined);
  if (globalPath) targets.push(globalPath);

  const release = () => {
    for (const lockPath of acquired.splice(0)) {
      try {
        const raw = JSON.parse(fs.readFileSync(lockPath, "utf8")) as { pid?: unknown };
        if (Number(raw.pid) === process.pid) fs.unlinkSync(lockPath);
      } catch {
        // Best effort release
      }
    }
  };

  for (const lockPath of targets) {
    try {
      fs.mkdirSync(path.dirname(lockPath), { recursive: true });
      fs.writeFileSync(lockPath, meta, { flag: "wx", encoding: "utf8" });
      acquired.push(lockPath);
    } catch {
      // If a contender already won the lock, fail cleanly and release any partial locks.
      if (fs.existsSync(lockPath)) {
        release();
        throw new Error(`Build lock contention at ${lockPath}`);
      }
    }
  }
  return { lockPaths: [...acquired], release };
}

function toolchainArgs(cwd: string): string[] {
  try {
    const raw = fs.readFileSync(path.join(cwd, "lean-toolchain"), "utf8").trim();
    const match = raw.match(/^leanprover\/lean4:(v\d+\.\d+\.\d+(?:-[^\s]+)?)$/);
    return match ? [`+${match[1]}`] : [];
  } catch {
    return [];
  }
}

function buildEnv(extra?: NodeJS.ProcessEnv): NodeJS.ProcessEnv {
  const env = { ...process.env, ...(extra ?? {}) };
  const elanBin = path.join(os.homedir(), ".elan", "bin");
  const currentPath = env.PATH || "";
  if (fs.existsSync(elanBin) && !currentPath.split(path.delimiter).includes(elanBin)) {
    env.PATH = `${elanBin}${path.delimiter}${currentPath}`;
  }
  return env;
}

function runStep(
  cwd: string,
  args: string[],
  timeoutMs: number,
  env: NodeJS.ProcessEnv,
): Promise<{ exitCode: number; output: string; timedOut: boolean }> {
  return new Promise((resolve) => {
    const child = spawn("lake", args, {
      cwd,
      env,
      stdio: ["ignore", "pipe", "pipe"],
      detached: true,
    });
    let output = "";
    let settled = false;
    let timedOut = false;
    const append = (chunk: Buffer | string) => {
      output += chunk.toString();
      if (output.length > 512 * 1024) output = output.slice(-512 * 1024);
    };
    child.stdout?.on("data", append);
    child.stderr?.on("data", append);
    const kill = (signal: NodeJS.Signals) => {
      try {
        if (child.pid) process.kill(-child.pid, signal);
        else child.kill(signal);
      } catch {
        try { child.kill(signal); } catch { /* best effort */ }
      }
    };
    const timer = timeoutMs > 0 ? setTimeout(() => {
      timedOut = true;
      kill("SIGTERM");
      const force = setTimeout(() => kill("SIGKILL"), 1_000);
      force.unref();
    }, timeoutMs) : undefined;
    const finish = (exitCode: number) => {
      if (settled) return;
      settled = true;
      if (timer) clearTimeout(timer);
      resolve({ exitCode, output, timedOut });
    };
    child.on("error", (err) => {
      append(`\n${err.message}\n`);
      finish(1);
    });
    child.on("close", (code) => finish(code ?? 1));
  });
}

/** Run clean/cache/build steps in order, stopping at the first failure. */
export async function runLakeBuild(options: {
  cwd: string;
  clean?: boolean;
  fetchCache?: boolean;
  timeoutMs?: number;
  env?: NodeJS.ProcessEnv;
}): Promise<LakeBuildResult> {
  const started = Date.now();
  const timeoutMs = options.timeoutMs ?? 600_000;
  const prefix = toolchainArgs(options.cwd);
  const env = buildEnv(options.env);
  const steps: string[][] = [];
  if (options.clean) steps.push(["clean"]);
  if (options.fetchCache) steps.push(["exe", "cache", "get"]);
  steps.push(["build"]);

  const commands: string[][] = [];
  let exitCode = 0;
  let timedOut = false;
  let output = "";
  for (const step of steps) {
    commands.push(step);
    const result = await runStep(options.cwd, [...prefix, ...step], timeoutMs, env);
    output += result.output;
    if (output.length > 512 * 1024) output = output.slice(-512 * 1024);
    exitCode = result.exitCode;
    timedOut = result.timedOut;
    if (exitCode !== 0) break;
  }
  return {
    commands,
    exitCode,
    output,
    durationMs: Date.now() - started,
    timedOut,
  };
}