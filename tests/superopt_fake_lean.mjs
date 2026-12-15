import cp from "node:child_process";
import fs from "node:fs";
import { syncBuiltinESMExports } from "node:module";
import path from "node:path";

export function fakeLeanFixture(t, root, version, symbol) {
  const binDir = path.join(root, "bin");
  fs.mkdirSync(binDir, { recursive: true });
  const compilerPath = path.join(binDir, process.platform === "win32" ? "lean.exe" : "lean");
  const script = path.join(binDir, "fake-lean.mjs");
  fs.writeFileSync(compilerPath, "compiler identity fixture", { mode: 0o755 });

  const { execFileSync, spawn } = cp;
  // Keep the async stdin replay path while fixing the fixture's executable and version.
  cp.execFileSync = (command, args, options) => command === compilerPath && args[0] === "--version"
    ? `Lean (version ${version}, fixture)`
    : execFileSync(command, args, options);
  cp.spawn = (command, args, options) => command === compilerPath
    ? spawn(process.execPath, [script, ...args], options)
    : spawn(command, args, options);
  syncBuiltinESMExports();
  t.after(() => {
    cp.execFileSync = execFileSync;
    cp.spawn = spawn;
    syncBuiltinESMExports();
  });

  return {
    compilerPath,
    write(axiomLine, { countFile = "", failOnTerm = "" } = {}) {
      if (countFile) fs.writeFileSync(countFile, "");
      fs.writeFileSync(script, [
        'import fs from "node:fs";',
        'if (process.argv[2] !== "--stdin") process.exit(2);',
        'const input = fs.readFileSync(0, "utf8");',
        countFile ? `fs.appendFileSync(${JSON.stringify(countFile)}, "call\\n");` : "",
        `const failOnTerm = ${JSON.stringify(failOnTerm)};`,
        `const axiomLine = failOnTerm && input.includes(failOnTerm)
          ? "depends on axioms: [propext, sorryAx]"
          : ${JSON.stringify(axiomLine)};`,
        `console.log(${JSON.stringify(`'${symbol}' `)} + axiomLine);`,
      ].join("\n"));
    },
  };
}
