# lean-lsp (lean4-lsp-mcp): AI Agent Instructions & Tool Reference

> **Purpose**: High-speed interactive Lean 4 proving, sub-millisecond `.ilean` navigation, semantic + literature search, counterexample falsification, AltProof tactic advising, and certified axiom auditing.
> **Golden Rule**: NEVER edit a `.lean` file with `trace_state` or run a slow `lake build` loop just to inspect a proof state or look up a symbol. Use `lean_goal`, `lean_diagnostics`, `lean_lookup_symbol`, and `lean_search` first.

---

## 1. Quick Decision Matrix: Which Tool to Call?

| Task | Tool to Call | Latency | Requires `lake serve`? |
| :--- | :--- | :--- | :--- |
| Inspect live tactic proof state (`|- ...`) at cursor | `lean_goal` (`target: "tactic"` or `"filtered"`) | ~50-200 ms | Yes (auto-managed via broker) |
| Inspect expected type of a hole `_` or subterm | `lean_goal` (`target: "term"`) | ~50-200 ms | Yes |
| Get ranked tactic advice, route hints, & static abstract-interpretation certificates (`NatSubTruncation`, `NatDivModByZero`) | `lean_goal` (`target: "altproof"`) or `lean_metrics` (`action: "altproof"`) | < 10 ms (offline) / ~100 ms (live) | Optional |
| Get all compiler errors, warnings, & unsolved goals for a file | `lean_diagnostics` | ~100-500 ms | Yes |
| Get imports and declaration signatures/ranges without reading the whole file | `lean_file_outline` | ~100-500 ms live, < 10 ms source fallback | Optional |
| Build the project with optional clean/cache steps | `lean_build` | build-dependent | No (spawns `lake` directly) |
| Get resolved “Try This” edits / quick fixes for a line | `lean_code_actions` | ~100-500 ms | Yes |
| Inspect panel widgets / widget JavaScript at a position | `lean_get_widgets` / `lean_get_widget_source` | ~100-500 ms | Yes |
| Get premises for `simp`/`aesop` at the current goal | `lean_hammer_premise` | server-dependent | Yes (plus premise server) |
| Test if a theorem statement is false before proving it | `lean_counterexample_search` | ~2-15 s | No (isolated scratch process) |
| Find where a theorem/def/structure is defined (file & line) | `lean_lookup_symbol` | < 5 ms | **No** (reads `.ilean` cache) |
| Find what constants a declaration uses or what uses it | `lean_decl_references` | < 5 ms | **No** (reads `.ilean` cache) |
| Check module imports or reverse `importedBy` blast radius | `lean_module_hierarchy` or `lean_metrics` (`action: "hierarchy"`) | < 5 ms | **No** (reads `.ilean` cache) |
| Search local declarations, Loogle, LeanSearch, Reservoir, arXiv, or ITP Ontology | `lean_search` (`source: "code" | "loogle" | "ontology" | "reservoir" | "arxiv" | "book" | "handbook" | "concordance" | "graph"`) | < 20 ms (local) | **No** |
| Look up a concept in author-curated textbook indexes (Cousot, Pierce SF, Chlipala CPDT, Nipkow, Harrison, etc.) | `lean_book_index_lookup` | < 10 ms | **No** |
| Translate a proof concept or tactic across Lean 4, Coq/Rocq, Isabelle, HOL Light, Agda | `lean_cross_itp_concordance` | < 10 ms | **No** |
| Verify a theorem depends only on standard axioms (`propext`, `Classical.choice`, `Quot.sound`) | `lean_axiom_closure` (single symbol) or `lean_metrics` (`action: "axiom_audit"`, directory/file) | ~1-3 s / < 50 ms | **No** |
| Run a quick standalone `#check`, `#eval`, or `#synth` snippet without touching files | `lean_exec` | ~1-3 s | **No** (`lean --stdin`) |
| Audit Lean Blueprint coverage (`\leanok`, `\uses`), generate LaTeX scaffolds, or Layer-4 Zettels | `lean_blueprint` (`action: "status" | "scaffold" | "zettel" | "skeleton" | "walkthrough" | "graph_neighborhood"`) | < 100 ms | **No** |
| Kernel-verified auto-slimming of multi-line tactic proofs via `lean-analyzer` `ALTPROOF-ROUTE` quickfix spans | `lean_autoslim` (or `lean_metrics` `action: "autoslim"`) | ~0.5-5 s | Optional (uses warm LSP or `lake env lean`) |
| Tree-shake a corpus down to minimal declaration/module slice (with optional double-blind anonymization & `.tar.gz` archive) | `lean_tree_shake` (or `lean_metrics` `action: "tree_shake"`) | < 200 ms (dry-run) | **No** (reads `.ilean` + `lean-analyzer parse --spans`) |
| Recover when live goals look stale after an external file edit | `lean_resync` (or `lean_server_status` to inspect workers) | ~50 ms | Yes |

---

## 2. How to Invoke in Antigravity (`call_mcp_tool`)

All `lean-lsp` tools are registered under `ServerName: "lean-lsp"`. Call them via `call_mcp_tool`:

```json
{
  "ServerName": "lean-lsp",
  "ToolName": "lean_goal",
  "Arguments": {
    "filePath": "MyProject/QualityGates.lean",
    "line": 42,
    "col": 5,
    "target": "filtered"
  }
}
```

---

## 3. Exact Parameter Signatures & Copy-Paste Examples (All 23 Tools)

### 3.1 Interactive Proving & Diagnostics

#### `lean_goal`
Queries tactic goals, filtered goals, expected term types, or the AltProof advisor.
- **Required**: `filePath` (string), `line` (integer, **1-indexed**).
- **Optional**:
  - `col` (integer, **1-indexed**, default `1`; alias: `character`)
  - `target` (`"tactic" | "term" | "filtered" | "altproof"`, default `"tactic"`)
  - `filter` (`"all" | "hypotheses" | "target"`)
  - `hideTypeclasses` (boolean), `hideInaccessible` (boolean), `onlyTarget` (boolean), `maxGoals` (integer, default `3`)
  - `goal` (string, explicit goal text for offline `target: "altproof"`), `proof` (string, proof block for `target: "altproof"`), `format` (`"markdown" | "json"`)
- **Cursor Rule**: Place `line` inside the `by` block (on a tactic line or `sorry`), **never** on line 1 or the `theorem` header (headers return `no goals`).
- **Examples**:
  ```json
  {"filePath": "MyProject/Tactics.lean", "line": 120, "col": 3, "target": "filtered"}
  {"filePath": "MyProject/Tactics.lean", "line": 120, "col": 12, "target": "term"}
  {"filePath": "MyProject/Tactics.lean", "line": 120, "target": "altproof", "goal": "a + b <= 100"}
  ```

#### `lean_diagnostics`
Returns live compiler elaboration errors, warnings, unsolved goals, AND static abstract-interpretation certificates (`NatSubTruncation` for `a - b` without `b <= a`, `NatDivModByZero` for `/ d` without `0 < d`).
- **Required**: `filePath` (string).
- **Optional**: `maxWaitMs` (integer, default `4000`).
- **Example**:
  ```json
  {"filePath": "MyProject/QualityGates.lean", "maxWaitMs": 4000}
  ```

#### `lean_counterexample_search`
Synthesizes and executes a Plausible property test in an isolated scratch directory outside the repo (never touches zero-sorry gates), with automatic Galois-guided interval domain pruning (`a <= 100`, `0 < d`, `a + b <= 100`) and AST threshold constant extraction.
- **Required**: `filePath` (string), `theoremName` (string, bare or qualified name).
- **Optional**:
  - `samples` (integer, default `100`, max `10000`)
  - `budgetMs` (integer, default `60000`, max `120000`)
  - `strategy` (`"slice" | "dense"`, default `"slice"`; use `"dense"` to probe multiple size schedules and binder orders)
  - `probeBudgetMs` (integer, default `15000`)
  - `imports` (array of strings, e.g. `["MyProject.Testing.Samplers"]`)
- **Example**:
  ```json
  {"filePath": "MyProject/QualityGates.lean", "theoremName": "gate_monotone", "strategy": "dense", "samples": 200}
  ```

#### `lean_exec` (and legacy alias `lean_run_code`)
A server serving a repository with a nested Lake project can select that project per call:
`{"code":"import MyProject.Core\n#check Nat", "projectRoot":"path/to/lean-project"}`.
The directory must resolve inside the served workspace. This selects its Lake
context without rebinding other tools; a configured parent compiler context is
not inherited by a different nested root. An explicitly supplied `context` still
selects its exact admitted compiler and module roots. Compiler errors, timeouts,
and unavailable environments return MCP `isError: true`; successful user output
is never classified by searching its text for the word "Error".

Runs Lean 4 code through an argument-vector invocation without creating temporary files: `lake env lean --stdin` for a Lake root, otherwise the explicitly admitted compiler.
- **Required**: `code` (string).
- **Optional**: `timeoutMs` (integer, default `15000`), `context` (trusted exact compiler context; see below).
- **Example**:
  ```json
  {"code": "import Mathlib.Data.Nat.Basic\n#check Nat.sub_add_cancel"}
  ```

#### Explicit exact compiler context (experimental)
`lean_exec` and `lean_ffi` accept optional `context`:
```json
{"compilerPath":"/absolute/installed/toolchain/bin/lean","targetVersion":"4.35.0","moduleRoots":["/absolute/admitted/modules"]}
```
For read-only `lean_ffi` (including legacy FFI aliases), a request context is accepted only when it exactly matches the context admitted by the embedding host through `new McpServer(projectRoot, context)`. Without that host admission, request-selected executable paths are refused **before any version probe**. Supplying a path named `lean` is not host admission. `lean_exec` is a separate execution-capability tool: authorized execution callers can supply its context without granting that selection privilege to inspection callers. Context is never automatically loaded from project files. Only these three fields are accepted: no arbitrary command, args, or environment. The executable and module directories must exist. Compiler paths whose realpath differs from their normalized absolute spelling (including `lean` → `lean-real` symlinks or parent-directory indirection) are explicitly unsupported: admit a direct installed `lean` binary. This avoids silently changing argv0-dependent shim semantics and makes validation idempotent; not every elan launcher path is supported. The exact version is probed before source checking; a mismatch is `environment_unavailable`, not a source diagnostic. Module roots replace inherited `LEAN_PATH` (an empty array admits no extra module roots). A markerless standalone file needs an explicit module root; neither its directory name nor global search paths declare a target.

Without context, existing Lake/toolchain-pin behavior remains; root discovery uses the nearest Lake or `lean-toolchain` marker consistently. Worker sessions include pin content and host-admitted context in their identity; changing either replaces the session and rejects retired replies. An embedding host can set worker context through an exported manager instance: `manager.setLeanContext(context)` (or `new FileWorkerManager(projectRoot, context)`). This prototype does **not** add context arguments to `lean_diagnostics`/`lean_goal`, nor does an exec/FFI request reconfigure worker sessions. Runtime-header inspection is resolved per invocation, never from a process-global compiler-prefix cache. This does not certify compatibility against a target that was never declared, build imports automatically, or relax workspace build locks/analyzer routing.

#### `lean_resync` & `lean_server_status`
- `lean_resync`: `{"filePath": "MyProject/QualityGates.lean"}`: forces disk re-read and `textDocument/didChange` bump when goals look stale after external edits.
- `lean_server_status`: `{}`: reports active `lake serve` broker attachment, project root, open files, and worker RSS memory.

---

### 3.2 Offline `.ilean` Navigation & Dependency DAG (< 5 ms, No `lake serve` Required)

#### `lean_lookup_symbol`
Finds exact file path, 1-based line/column range, and declaring module for any compiled declaration.
- **Required**: `symbol` (string).
- **Example**:
  ```json
  {"symbol": "MyProject.QualityGates.GateConfig"}
  ```

#### `lean_decl_references`
Queries the `.ilean` declaration reference graph: which constants `symbol` uses (`uses`), and which declarations use `symbol` (`usedBy`).
- **Required**: `symbol` (string).
- **Optional**: `direction` (`"uses" | "usedBy" | "both"`, default `"both"`), `limit` (integer, default `50`).
- **Example**:
  ```json
  {"symbol": "MyProject.QualityGates.gatePass", "direction": "usedBy", "limit": 25}
  ```

#### `lean_module_hierarchy`
Traverses the module import DAG (`imports` / `importedBy`) with cycle detection. Always run `direction: "importedBy"` before changing a public signature!
- **Required**: `moduleName` (string, dot-separated, e.g. `"MyProject.Tactics"`).
- **Optional**: `direction` (`"imports" | "importedBy" | "both"`, default `"both"`), `transitive` (boolean, default `false`), `maxDepth` (integer, default `20`).
- **Example**:
  ```json
  {"moduleName": "MyProject.QualityGates", "direction": "importedBy", "transitive": true}
  ```

#### `lean_dependency_subgraph`
Renders the import subgraph around a module in Mermaid, DOT, or JSON.
- **Required**: `moduleName` (string).
- **Optional**: `maxDepth` (integer, default `5`), `format` (`"mermaid" | "dot" | "json"`, default `"mermaid"`).
- **Example**:
  ```json
  {"moduleName": "MyProject.Dynamics.StageMatrix", "maxDepth": 3, "format": "mermaid"}
  ```

---

### 3.3 Unified Search, Book Indexes & Cross-ITP Concordance

#### `lean_search`
Unified multi-source search dispatcher.
- **Required**: `query` (string).
- **Optional**:
  - `source` (`"code" | "loogle" | "ontology" | "arxiv" | "datasets" | "reservoir" | "book" | "handbook" | "concordance" | "symbol" | "graph" | "local"`, default `"code"`)
  - `limit` (integer, default `10`)
  - `prover` (string, e.g. `"lean4"`, `"coq"`, `"isabelle"`, `"hol_light"`)
  - `source_prover` (string), `target_prover` (string)
  - `book` (string, substring filter on book corpus ID)
  - `category` (string, arXiv category e.g. `"cs.LO"`, `"math.CT"`)
- **Examples**:
  ```json
  {"query": "Finset.sum_le_sum", "source": "code", "limit": 10}
  {"query": "?a - ?b + ?b = ?a", "source": "loogle"}
  {"query": "Galois connection", "source": "ontology", "prover": "lean4"}
  {"query": "weak topological ordering", "source": "book", "book": "cousot"}
  ```

#### `lean_book_index_lookup`
Direct lookup in the 65+ author-curated textbook & monograph back-of-the-book indexes (`data/itp-ontology/book-indexes/*.index.json`).
- **Required**: `term` (string). **NOTE**: the parameter name is `term`, NOT `query`!
- **Optional**: `book` (string, e.g. `"cousot"`, `"pierce"`, `"chlipala"`), `prover` (string, e.g. `"lean4"`, `"coq"`, `"isabelle"`, `"hol_light"`).
- **Example**:
  ```json
  {"term": "octagon domain", "book": "cousot-abstract-interpretation-2021"}
  ```

#### `lean_cross_itp_concordance`
Maps concepts, tactics, and idioms across prover families (`lean4`, `coq`, `isabelle`, `hol_light`, `agda`, `metamath`).
- **Required**: `concept` (string). **NOTE**: the parameter name is `concept`, NOT `query`!
- **Optional**: `source_prover` (string), `target_prover` (string).
- **Example**:
  ```json
  {"concept": "generalizing induction", "source_prover": "coq", "target_prover": "lean4"}
  ```

---

### 3.4 Metrics, AltProof, Blueprints, Zettels, Axioms & FFI

#### `lean_metrics`
Consolidated project/module metrics, architecture projections, and AltProof analysis.
- **Required**: `target` (string: file path, directory path, module name, or goal string).
- **Optional**:
  - `action` (`"census" | "hierarchy" | "subgraph" | "bigraph" | "axiom_audit" | "altproof" | "autoslim" | "tree_shake" | "proof_fidelity"`, default `"census"`)
  - `format` (`"markdown" | "json" | "summary" | "mermaid" | "dot"`, default `"markdown"`)
  - `goal` (string, for `action: "altproof"`), `proof` (string, for `action: "altproof"`)
  - `direction` (`"imports" | "importedBy" | "both"`), `transitive` (boolean), `maxDepth` (integer)
- **Examples**:
  ```json
  {"target": "MyProject/Foundations/CS", "action": "census", "format": "summary"}
  {"target": "MyProject/Foundations/CS", "action": "axiom_audit"}
  {"target": "MyProject/QualityGates.lean", "action": "altproof", "goal": "g1 <= g2"}
  ```

#### Compiled kernel census (`lean_metrics`, `action: "kernel_census"`)

Static `action: "census"` remains a source scan. For compiled proof coverage:

```json
{"action":"kernel_census","target":".","prefix":"MyProject","mode":"check","format":"json"}
```

The target must be a Lake project inside the served workspace. Check mode is the
read-only default: it validates the stored receipt, SHA-256 source/artifact/config
and compiler/import context, without starting Lean or a build. Imported digests
are reused only when resolved path, device, inode, size, mtime and ctime match
the verified snapshot and the timestamp is at least two seconds old. Set
`rehashImports: true` to read and hash every import again; this can take minutes. Missing, legacy,
failed, malformed and stale evidence is never `gateEligible: true`.

Use `mode: "rebuild"` explicitly to build all selected source modules, replay
eligible constants and write a fresh receipt plus logs. `receiptPath` defaults
to `.lake/kernel-census/<prefix>.json` inside the target project. Symlink and
out-of-project destinations are refused. Check defaults to 120 seconds; rebuild
to 20 minutes; `timeoutMs` may be 1,000 through 3,600,000. On POSIX, timeout kills
the adapter process group, including build children. Server disposal, EOF and
shutdown signals also terminate active adapter groups.

Use an MCP installation nested inside the proof-skills toolkit, or configure
`LEAN_PROOF_SKILLS_ROOT` in the server environment. A requested project cannot
supply an executable adapter. A missing
optional toolkit reports `unavailable`. The same generic Python adapter is the
producer and freshness checker; the MCP layer does not implement another audit.

Results distinguish unique compiled constants, replayed eligible constants,
private theorem constants, unsafe/partial exclusions and the transitive axiom
footprint. External imported library bodies remain the replay base; discarded
anonymous examples are not serialized theorem constants. Large manifests remain
in the receipt. Because rebuild can write build outputs, tool metadata declares
`lean_metrics` may write even though check itself is read-only.

#### `lean_module_census`
Direct declaration census over a directory or `.lean` file.
- **Required**: `targetPath` (string).
- **Example**:
  ```json
  {"targetPath": "MyProject/Epistemics"}
  ```

#### `lean_axiom_closure`
Runs `#print axioms <symbol>` via `lake env lean --stdin` to verify zero `sorryAx` or non-standard axioms in the transitive closure.
- **Required**: `symbol` (string).
- **Optional**: `module` (string, declaring module to import first, e.g. `"MyProject.QualityGates"`).
- **Example**:
  ```json
  {"symbol": "MyProject.Foundations.CS.AbstractInterpretation.OctagonBound.sum_diff_double_bound", "module": "MyProject.Foundations.CS.AbstractInterpretation"}
  ```

#### `lean_blueprint` (plus specialized `lean_blueprint_scaffold` and `lean_proof_skeleton`)
Audits Lean Blueprint alignment or generates LaTeX blueprint macros, proof skeletons, pedagogical walkthroughs, and Layer-4 Zettels.
- **Optional / Context-dependent**:
  - `action` (`"status" | "scaffold" | "zettel" | "skeleton" | "walkthrough" | "graph_neighborhood"`, default `"status"`)
  - `symbol` (string, required for `scaffold`, `zettel`, `walkthrough`)
  - `filePath` (string, required for `skeleton` if `symbol` omitted)
  - `sectionId` (string, required for `graph_neighborhood`)
  - `formalizationDir` (string), `blueprintDir` (string), `outputPath` (string), `format` (`"markdown" | "json" | "summary"`)
- **Examples**:
  ```json
  {"action": "status", "formalizationDir": "MyProject", "blueprintDir": "blueprint/src", "format": "summary"}
  {"action": "scaffold", "symbol": "MyProject.QualityGates.gate_monotone"}
  {"action": "skeleton", "filePath": "MyProject/QualityGates.lean", "symbol": "gate_monotone"}
  ```

#### `lean_ffi`
Inspects Lean 4 C FFI `@[extern]` bindings, C headers, and `lean --print-prefix` sysroot flags.
- **Optional**: `action` (`"inspect_env" | "resolve_symbol" | "verify_headers" | "sysroot"`, default `"inspect_env"`), `externName` (string), `cHeaderPath` (string).

#### `lean_autoslim` (and `lean_metrics` `action: "autoslim"`)
Discovers exact `by ...` proof-span quickfixes via `lean-analyzer lint --format=json`, tests ranked candidate tactics against the real Lean 4 elaborator/kernel (Virtual LSP `didChange` + `$/lean/fileProgress` or batch `lake env lean`), and accepts only strictly shorter, `0`-error / `0`-warning / `0`-`sorry` replacements.
- **Required**: `filePath` (string) or `filePaths` (nonempty array).
- **Optional**: `apply` (boolean, default `false` dry-run), `mode` (`"auto" | "lsp" | "batch"`, default `"auto"`), `allowAltProofImport` (boolean, default `false`), `routes` (array of strings), `maxCandidates` (integer, default `50`), `timeoutMs` (integer, default `25000`), `format` (`"json" | "markdown"`, default `"json"`), `checkpointDir` (string), `resume` (boolean, default `true`), `groupSize` (integer 1..32, default `4`), `maxVerificationAttempts` (nonnegative total compiler budget across all files, default unlimited).
- Progress defaults to `.lake/autoslim-checkpoints`. Candidates are ranked by potential reduction before the per-file cap. The verifier checks cumulative groups and bisects failures. Exact-content verdicts and group decisions survive restarts; changed source, compiler, tooling or compiled dependencies invalidate progress. Every final result with accepted edits requires a fresh strict compiler check, including dry runs.
- Budget exhaustion, inconclusive verification and final-check failure return `completed: false`, a `stopReason` and durable progress, with no source write for that file. Batch receipts retain independently completed files. CLI exits nonzero for incomplete receipts. If an exception prevents a per-file attempt receipt, the batch conserves its remaining budget. Receipts expose cache hits, resumed candidates, group checks, bisections and final-check status.
- CLI equivalents are `--checkpoint-dir`, `--fresh`, `--group-size` and `--max-attempts`. A fresh run archives the previous journal generation without replaying it. Checkpoint and source paths refuse symlink components. The source comparison and rename protect observed co-edits but are not an atomic compare-and-swap against uncoordinated writers.
- **Examples**:
  ```json
  {"filePath": "MyProject/Tests/StageMatrix.lean", "apply": false, "format": "markdown"}
  {"filePath": "MyProject/Tests/StageMatrix.lean", "apply": true, "allowAltProofImport": true}
  ```

#### `lean_tree_shake` (and `lean_metrics` `action: "tree_shake"`)
Computes the exact transitive declaration/module closure of one or more entry modules from `.ilean` reference graphs, slices unreachable `theorem`/`lemma`/`def`/`abbrev`/`example` spans via `lean-analyzer parse --spans`, rewrites transitive `import` DAGs without cycles, and optionally emits an anonymized standalone Lake project and metadata-scrubbed `.tar.gz` supplementary archive.
- **Required**: `entryModules` (array of strings, or `target` string).
- **Optional**: `granularity` (`"declaration" | "module"`, default `"declaration"`), `outputDir` (string), `archivePath` (string), `anonymize` (boolean, default `false`), `packageName` (string), `forbiddenPatterns` (array of strings), `verifyBuild` (boolean, default `false`), `timeoutMs` (integer, default `600000`), `format` (`"json" | "markdown"`, default `"json"`).
- **Examples**:
  ```json
  {"entryModules": ["MyProject.Synthesis.Concordance"], "granularity": "declaration", "format": "markdown"}
  {"entryModules": ["MyProject.Synthesis.Concordance"], "archivePath": "/tmp/anon_supplement.tar.gz", "anonymize": true, "verifyBuild": true}
  ```

---

## 4. Top 5 Parameter Pitfalls to Avoid

1. **Wrong parameter name in `lean_book_index_lookup` and `lean_cross_itp_concordance`**:
   - `lean_book_index_lookup` requires `term` (NOT `query`, and `prover`, NOT `prover_filter`).
   - `lean_cross_itp_concordance` requires `concept` (NOT `query`).
   - If you prefer passing `query`, call `lean_search` with `source: "book"` or `source: "concordance"` (which accepts `query`, `term`, or `concept` interchangeably).
2. **1-Indexed Line and Column Numbers**:
   - `lean_goal` uses **1-based** `line` and `col` (or `character`). Never pass 0-based coordinates.
3. **Querying `lean_goal` on Theorem Headers**:
   - Querying `lean_goal` on the `theorem foo ... :=` header line returns `no goals`. Always pass the line number **inside** the `by` block (on the first tactic line or on `sorry`).
4. **Inaccessible Dagger Variables (`x+` / `h+`)**:
   - Use `lean_goal` with `target: "filtered"` (or `hideInaccessible: false` to see them) and bind inaccessible variables explicitly via `rename_i` or `rcases` before referencing them in tactics.
5. **Passing `module` to `lean_axiom_closure`**:
   - Always pass `"module": "<DeclaringModule>"` alongside `"symbol": "<FullSymbolName>"` so `lean --stdin` imports the compiled `.olean` before running `#print axioms`.
