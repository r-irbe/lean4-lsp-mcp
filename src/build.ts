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