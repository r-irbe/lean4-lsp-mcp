// src/build.ts
// Guarded, bounded `lake` command execution for the lean_build tool.

import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { randomUUID } from "node:crypto";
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

function parseOptionalNonNegEnv(name: string): number | undefined {
  const raw = process.env[name];
  if (raw === undefined || raw.trim().length === 0) return undefined;
  const parsed = Number(raw.trim());
  return Number.isFinite(parsed) && parsed >= 0 ? parsed : undefined;
}

function resolveGateDir(explicit?: string): string | undefined {
  for (const candidate of [
    explicit,
    process.env.HOST_RESOURCE_GATE_DIR,
    process.env.PI_FLEET_RESOURCE_GATE_DIR,
  ]) {
    if (candidate !== undefined && candidate.trim().length > 0) {
      return path.resolve(candidate.trim());
    }
  }
  return DEFAULT_GATE_DIR;
}

function readProcessStartTime(pid: number): string | undefined {
  try {
    const stat = fs.readFileSync(`/proc/${pid}/stat`, "utf8");
    const end = stat.lastIndexOf(")");
    if (end === -1) return undefined;
    const fields = stat.slice(end + 2).split(" ");
    return fields[19] || undefined;
  } catch {
    return undefined;
  }
}

function isLocalPidAlive(pid: number): boolean {
  if (!Number.isInteger(pid) || pid < 1) return false;
  try {
    process.kill(pid, 0);
    return true;
  } catch (err: unknown) {
    const code = typeof err === "object" && err !== null && "code" in err
      ? (err as { code?: unknown }).code
      : undefined;
    return code === "EPERM";
  }
}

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
  const hostname = os.hostname();
  let reservedRamGb = 0;
  for (const entry of entries) {
    if (!entry.endsWith(".json")) continue;
    try {
      const rec = JSON.parse(fs.readFileSync(path.join(leasesDir, entry), "utf8")) as {
        schema?: unknown;
        acquiredAtMs?: unknown;
        durationMs?: unknown;
        expiresAtMs?: unknown;
        pid?: unknown;
        startTime?: unknown;
        host?: unknown;
        cost?: { ramGb?: unknown };
      };
      if (rec.schema !== "host-resource-lease/1") continue;
      const effectiveExpiry =
        typeof rec.expiresAtMs === "number" && Number.isFinite(rec.expiresAtMs)
          ? rec.expiresAtMs
          : typeof rec.acquiredAtMs === "number" &&
              Number.isFinite(rec.acquiredAtMs) &&
              typeof rec.durationMs === "number" &&
              Number.isFinite(rec.durationMs) &&
              rec.durationMs > 0
            ? rec.acquiredAtMs + rec.durationMs
            : undefined;
      if (effectiveExpiry === undefined || now >= effectiveExpiry) continue;
      if (
        typeof rec.pid === "number" &&
        (!rec.host || rec.host === hostname)
      ) {
        if (!isLocalPidAlive(rec.pid)) continue;
        if (typeof rec.startTime === "string" && rec.startTime.length > 0) {
          const liveStart = readProcessStartTime(rec.pid);
          if (liveStart !== undefined && liveStart !== rec.startTime) continue;
        }
      }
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
  const memFloorGb = options?.memFloorGb ?? parseOptionalNonNegEnv("HOST_RESOURCE_MEM_FLOOR_GB");
  const rawResume = options?.memResumeGb ?? parseOptionalNonNegEnv("HOST_RESOURCE_MEM_RESUME_GB");
  const memResumeGb =
    memFloorGb !== undefined
      ? Math.max(memFloorGb, rawResume ?? memFloorGb)
      : rawResume;
  const gateDir = resolveGateDir(options?.gateDir);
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
      pressure,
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
    pressure,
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
  const waitMs = options?.waitMs ?? Math.max(0, parseOptionalNonNegEnv("LEAN_BUILD_WAIT_MS") ?? 0);
  const pollMs = Math.max(25, options?.pollIntervalMs ?? 500);
  for (;;) {
    const status = readHostMemoryStatus(options);
    const waitedMs = Math.max(0, Date.now() - start);
    if (status.admitted || (waitMs >= 0 && waitedMs >= waitMs)) {
      return { ...status, waitedMs };
    }
    await new Promise<void>((resolve) => {
      const t = setTimeout(resolve, pollMs);
      t.unref?.();
    });
  }
}

function isLockFileStale(lockPath: string, nowMs: number): boolean {
  let rawText: string;
  try {
    rawText = fs.readFileSync(lockPath, "utf8");
  } catch {
    return false;
  }
  try {
    const raw = JSON.parse(rawText) as {
      pid?: unknown;
      acquiredAt?: unknown;
      ttlMs?: unknown;
      startTime?: unknown;
    };
    const pid = Number(raw.pid);
    if (!Number.isInteger(pid) || pid < 1) return true;
    if (
      typeof raw.acquiredAt === "number" &&
      typeof raw.ttlMs === "number" &&
      nowMs - raw.acquiredAt > raw.ttlMs
    ) {
      return true;
    }
    if (!isLocalPidAlive(pid)) return true;
    if (typeof raw.startTime === "string" && raw.startTime.length > 0) {
      const liveStart = readProcessStartTime(pid);
      if (liveStart !== undefined && liveStart !== raw.startTime) return true;
    }
    return false;
  } catch {
    // Grace age guards against racing a contender mid-write.
    try {
      return Date.now() - fs.statSync(lockPath).mtimeMs > 5_000;
    } catch {
      return false;
    }
  }
}

/** Acquire local and (on Linux) global workspace build lockfiles for the duration of a build. */
export function acquireBuildLock(
  leanRoot: string,
  options?: { lane?: string; globalLockPath?: string; ttlMs?: number },
): BuildLockHandle {
  const acquired: Array<{ lockPath: string; lockId: string }> = [];
  const lockId = randomUUID();
  const acquiredAt = Date.now();
  const ttlMs = options?.ttlMs ?? 30 * 60 * 1000;
  const meta = JSON.stringify({
    lockId,
    pid: process.pid,
    startTime: readProcessStartTime(process.pid),
    lane: options?.lane ?? "lean4-lsp-mcp:lean_build",
    target: leanRoot,
    acquiredAt,
    ttlMs,
    timestamp: new Date(acquiredAt).toISOString(),
  });
  const targets: string[] = [path.join(leanRoot, ".lake", "build", ".lake.lock")];
  const globalPath =
    options?.globalLockPath ??
    (process.platform === "linux" && fs.existsSync("/dev/shm")
      ? "/dev/shm/lean_global_workspace.lock"
      : undefined);
  if (globalPath) targets.push(globalPath);

  const release = () => {
    for (const entry of acquired.splice(0)) {
      try {
        const raw = JSON.parse(fs.readFileSync(entry.lockPath, "utf8")) as {
          pid?: unknown;
          lockId?: unknown;
        };
        if (Number(raw.pid) === process.pid && (raw.lockId === undefined || raw.lockId === entry.lockId)) {
          fs.unlinkSync(entry.lockPath);
        }
      } catch {
        // Best effort release
      }
    }
  };

  for (const lockPath of targets) {
    fs.mkdirSync(path.dirname(lockPath), { recursive: true });
    for (let attempt = 0; attempt < 2; attempt += 1) {
      const tmpPath = `${lockPath}.tmp.${process.pid}.${randomUUID()}`;
      try {
        // Publish metadata atomically so contenders never see a 0-byte file.
        fs.writeFileSync(tmpPath, meta, { encoding: "utf8" });
        fs.linkSync(tmpPath, lockPath);
        try {
          fs.unlinkSync(tmpPath);
        } catch {
          // Best effort temp cleanup
        }
        acquired.push({ lockPath, lockId });
        break;
      } catch (err: unknown) {
        try {
          fs.unlinkSync(tmpPath);
        } catch {
          // Ignore missing temp file
        }
        const code = typeof err === "object" && err !== null && "code" in err
          ? (err as { code?: unknown }).code
          : undefined;
        if (code !== "EEXIST") {
          release();
          throw err;
        }
        if (attempt === 0 && isLockFileStale(lockPath, acquiredAt)) {
          try {
            const reapPath = `${lockPath}.reap.${process.pid}.${randomUUID()}`;
            fs.renameSync(lockPath, reapPath);
            fs.unlinkSync(reapPath);
            continue;
          } catch {
            // Lost reap race
          }
        }
        release();
        throw new Error(`Build lock contention at ${lockPath}`);
      }
    }
  }
  return { lockPaths: acquired.map((a) => a.lockPath), release };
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