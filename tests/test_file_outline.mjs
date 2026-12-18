// tests/test_file_outline.mjs
// Pure source/LSP tests for the lean_file_outline builder.
import assert from "node:assert/strict";
import { test } from "node:test";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { McpServer } from "../src/index.ts";
import { buildLeanFileOutline, extractLeanImports, maskLeanComments } from "../src/outline.ts";

const SAMPLE = `import Init
namespace Demo
theorem add_comm (a b : Nat) : a + b = b + a := by
  omega
def square (n : Nat) : Nat := n * n
class Box (α : Type) where
  val : α
structure Pair where
  fst : Nat
  snd : Nat
instance : Inhabited Nat := ⟨0⟩
example (x : Nat) : x = x := rfl
end Demo
`;

function byName(outline, name) {
  return outline.declarations.find((d) => d.name === name);
}

test("imports ignore comments and preserve public/meta/all forms", () => {
  const source = `/- import Hidden.One -/
import Init.Prelude
public import Mathlib.Data.Nat.Basic
meta import Foo.Bar
import all Baz.Qux
def marker := "-- not a comment"
-- import Hidden.Two
`;
  assert.deepEqual(extractLeanImports(source), [
    "Init.Prelude", "Mathlib.Data.Nat.Basic", "Foo.Bar", "Baz.Qux",
  ]);
});

test("comment masking preserves length, strings, and line breaks", () => {
  const source = 'def marker := "-- keep" -- drop\n/- outer /- nested -/ done -/\ntheorem t : True := trivial\n';
  const masked = maskLeanComments(source);
  assert.equal(masked.length, source.length);
  assert.equal(masked.split("\n").length, source.split("\n").length);
  assert.ok(masked.includes('"-- keep"'));
  assert.ok(!masked.includes("drop"));
  assert.ok(!masked.includes("outer"));
  assert.ok(masked.includes("theorem t : True := trivial"));
});

test("source fallback extracts imports, declaration kinds, and signatures", () => {
  const outline = buildLeanFileOutline(SAMPLE, [], 100);
  assert.deepEqual(outline.imports, ["Init"]);
  assert.equal(outline.totalDeclarations, 6);
  assert.equal(byName(outline, "add_comm")?.kind, "theorem");
  assert.equal(byName(outline, "add_comm")?.typeSignature, "(a b : Nat) : a + b = b + a");
  assert.equal(byName(outline, "square")?.kind, "def");
  assert.equal(byName(outline, "square")?.typeSignature, "(n : Nat) : Nat");
  assert.equal(byName(outline, "Box")?.kind, "class");
  assert.equal(byName(outline, "Box")?.typeSignature, "(α : Type)");
  assert.equal(byName(outline, "Pair")?.kind, "structure");
  assert.equal(byName(outline, "instance")?.typeSignature, ": Inhabited Nat");
  assert.equal(byName(outline, "example")?.typeSignature, "(x : Nat) : x = x");
});

test("LSP document symbols supply ranges and source-derived kinds/signatures", () => {
  const symbols = [
    {
      name: "add_comm",
      kind: 6,
      range: { start: { line: 2, character: 0 }, end: { line: 3, character: 6 } },
      selectionRange: { start: { line: 2, character: 9 }, end: { line: 2, character: 17 } },
    },
    {
      name: "square",
      kind: 6,
      location: { uri: "file:///tmp/Demo.lean", range: { start: { line: 4, character: 0 }, end: { line: 4, character: 38 } } },
    },
  ];
  const outline = buildLeanFileOutline(SAMPLE, symbols, 100);
  assert.equal(outline.totalDeclarations, 2);
  const add = byName(outline, "add_comm");
  assert.equal(add?.startLine, 3);
  assert.equal(add?.endLine, 4);
  assert.equal(add?.kind, "theorem");
  assert.equal(add?.typeSignature, "(a b : Nat) : a + b = b + a");
  assert.equal(byName(outline, "square")?.kind, "def");
  assert.equal(byName(outline, "square")?.typeSignature, "(n : Nat) : Nat");
});

test("declaration kind uses selectionRange when range starts at a doc comment", () => {
  const source = `/-- A theorem with a doc comment. -/\ntheorem doc_thm : True := trivial\n`;
  const symbols = [{
    name: "doc_thm",
    kind: 6,
    range: { start: { line: 0, character: 0 }, end: { line: 1, character: 30 } },
    selectionRange: { start: { line: 1, character: 7 }, end: { line: 1, character: 14 } },
  }];
  const outline = buildLeanFileOutline(source, symbols, 10);
  assert.equal(outline.declarations[0]?.kind, "theorem");
  assert.equal(outline.declarations[0]?.typeSignature, ": True");
});

test("bounded results report the pre-truncation declaration count", () => {
  const source = Array.from({ length: 5 }, (_, i) => `theorem t${i} : True := trivial`).join("\n");
  const outline = buildLeanFileOutline(source, [], 2);
  assert.equal(outline.totalDeclarations, 5);
  assert.deepEqual(outline.declarations.map((d) => d.name), ["t0", "t1"]);
  assert.equal(outline.truncated, true);
});

test("McpServer dispatch falls back to a source outline when LSP is unavailable", async () => {
  const root = fs.mkdtempSync(path.join(fs.realpathSync(os.tmpdir()), "lean-outline-"));
  fs.writeFileSync(path.join(root, "A.lean"), SAMPLE);
  const server = new McpServer(root);
  const manager = server.getLakeManager();
  const original = manager.navigate.bind(manager);
  manager.navigate = async () => { throw new Error("no Lean server in test"); };
  try {
    const out = JSON.parse(await server.executeTool("lean_file_outline", { filePath: "A.lean" }));
    assert.equal(out.filePath, "A.lean");
    assert.equal(out.route, "source");
    assert.equal(out.lspFallback, true);
    assert.match(out.lspError, /no Lean server in test/);
    assert.equal(out.totalDeclarations, 6);
    assert.equal(out.declarations.find((d) => d.name === "square")?.typeSignature, "(n : Nat) : Nat");
  } finally {
    manager.navigate = original;
    server.dispose();
    fs.rmSync(root, { recursive: true, force: true });
  }
});

test("McpServer rejects non-Lean and out-of-root files", async () => {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "lean-outline-root-"));
  const outside = fs.mkdtempSync(path.join(os.tmpdir(), "lean-outline-outside-"));
  const outsideLean = path.join(outside, "Outside.lean");
  fs.writeFileSync(outsideLean, "theorem outside : True := trivial\n");
  const server = new McpServer(root);
  try {
    await assert.rejects(
      server.executeTool("lean_file_outline", { filePath: outsideLean }),
      /outside the project and admitted module roots/,
    );
    await assert.rejects(
      server.executeTool("lean_file_outline", { filePath: "A.txt" }),
      /expected a \.lean source file/,
    );
  } finally {
    server.dispose();
    fs.rmSync(root, { recursive: true, force: true });
    fs.rmSync(outside, { recursive: true, force: true });
  }
});