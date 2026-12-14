// tests/test_sota_upgrades.mjs
// Comprehensive SOTA Upgrades Test Suite for lean4-lsp-mcp:
//   - Question 2: lspRequestTimeoutMs (120000ms default + env override)
//   - Question 5 (Proposal 3): lean_multi_attempt (lsp / repl / pantograph + shiftBaselineKeys + goalShapeHash + col='both')
//   - Question 6 (Proposal 4A): Goedel-Prover-V2 <error> spans + APOLLO comment/string-safe sorrifyFailingLeafLines + solver cascade + Rule G-15
//   - Question 7 (Proposal 5): WASM single-source proof_fidelity_audit (OVER_CONCRETE_FIXED_ARITY, UNANNOTATED_COLLECTION_LITERAL, HAVE_SUBGOAL_NAT_TRUNCATION, KERNEL) + lean_minimal_hypotheses + lean_profile_proof
//   - Question 8 (Proposal 6): lean_search (similar_proofs BM25 + lean-explore dep boost, workspace_symbols RRF, detail='summary')
//   - Questions 4a, 10, 12b: lean_skill_dispatch, lean_theorem_preflight, and Multi-Prover Router (.v / .thy)
// Scoped Unicode policy (INV-001; typographic-free by default).

import assert from "node:assert";
import * as fs from "node:fs";
import * as path from "node:path";
import * as os from "node:os";
import "./test_theorem_preflight.mjs";
import {
  McpServer,
  FileWorkerManager,
  plainGoalText,
  lspRequestTimeoutMs,
  computeGoalShapeHash,
  shiftBaselineKeys,
  filterAttemptDiagnostics,
  buildAnnotatedErrorSpan,
  synthesizeApolloDiagnosticHint,
  tokenizeLeanCommentsAndStrings,
  sorrifyFailingLeafLines,
  REPAIR_SOLVER_CASCADE,
  synthesizeSubLemmaFromGoal,
  parseTheoremBindersForPruning,
  removeHypothesisFromHeader,
  retrieveSimilarProofsBM25,
  reciprocalRankFusion,
  auditLeanProofFidelity,
} from "../src/index.ts";

console.log("Running SOTA Upgrades Test Suite...");

// 1. Question 2: Cold-Start Timeout Fix (120000ms default + env override)
{
  const prev = process.env.LEAN_LSP_REQUEST_TIMEOUT_MS;
  delete process.env.LEAN_LSP_REQUEST_TIMEOUT_MS;
  assert.strictEqual(lspRequestTimeoutMs(), 120000, "default LSP request timeout is 120000ms");
  process.env.LEAN_LSP_REQUEST_TIMEOUT_MS = "180000";
  assert.strictEqual(lspRequestTimeoutMs(), 180000, "LEAN_LSP_REQUEST_TIMEOUT_MS overrides default");
  if (prev === undefined) delete process.env.LEAN_LSP_REQUEST_TIMEOUT_MS;
  else process.env.LEAN_LSP_REQUEST_TIMEOUT_MS = prev;
  console.log("  - Question 2 (lspRequestTimeoutMs): PASS");
}

// 2. Question 5: shiftBaselineKeys + filterAttemptDiagnostics + computeGoalShapeHash
{
  const baseline = [
    { line: 5, col: 1, severity: 1, message: "earlier error" },
    { line: 20, col: 3, severity: 1, message: "downstream error" },
  ];
  // Candidate tactic at line 10 expands by +2 lines (3-line snippet), shifting line 20 -> 22
  const current = [
    { line: 5, col: 1, severity: 1, message: "earlier error" },
    { line: 11, col: 5, severity: 1, message: "new tactic error inside snippet" },
    { line: 22, col: 3, severity: 1, message: "downstream error" },
  ];
  const shiftedKeys = shiftBaselineKeys(baseline, 10, 2);
  assert(shiftedKeys.has("22:3:1:downstream error"), "downstream error line shifted by +2");
  const filtered = filterAttemptDiagnostics(current, baseline, 10, 10, 2);
  assert.strictEqual(filtered.length, 1, "only new tactic error inside snippet window survives");
  assert.strictEqual(filtered[0].line, 11);

  const h1 = computeGoalShapeHash("```lean4\nx : Nat\n|- x = x\n```");
  const h2 = computeGoalShapeHash("x : Nat   |- x = x");
  assert.strictEqual(h1, h2, "goalShapeHash normalizes whitespace and fences");
  assert.strictEqual(computeGoalShapeHash("No active goals (proof complete)."), "SOLVED");
  assert.strictEqual(computeGoalShapeHash("no goals"), "SOLVED");
  assert.strictEqual(computeGoalShapeHash("```lean\nno goals\n```"), "SOLVED");
  assert.strictEqual(computeGoalShapeHash("```\nno goals\n```"), "SOLVED");
  assert.strictEqual(computeGoalShapeHash(""), "SOLVED");
  assert.strictEqual(computeGoalShapeHash(null), "UNAVAILABLE");
  assert.strictEqual(computeGoalShapeHash(undefined), "UNAVAILABLE");
  const quotedGoalHash = computeGoalShapeHash('|- "no goals" = s');
  assert.notStrictEqual(quotedGoalHash, "SOLVED", '|- "no goals" = s must not be treated as SOLVED');
  assert.notStrictEqual(quotedGoalHash, "UNAVAILABLE");
  assert.match(quotedGoalHash, /^[0-9a-f]{16}$/);

  // plainGoalText normalization
  assert.strictEqual(plainGoalText(null), null);
  assert.strictEqual(plainGoalText(undefined), null);
  assert.strictEqual(plainGoalText({}), null);
  assert.strictEqual(plainGoalText({ rendered: "|- x = x" }), "|- x = x");
  assert.strictEqual(plainGoalText({ rendered: "", goals: ["|- a", "|- b"] }), "|- a\n\n|- b");
  assert.strictEqual(plainGoalText({ goals: [] }), "");
  assert.strictEqual(plainGoalText({ rendered: "" }), "");
  console.log("  - Question 5 (shiftBaselineKeys, computeGoalShapeHash & plainGoalText): PASS");
}

// 3. Question 6: Goedel-Prover-V2 <error> spans + APOLLO comment/string-safe sorrifyFailingLeafLines + Rule G-15
{
  const srcLines = [
    "theorem foo (a b : Nat) : a - b + b = a := by",
    "  omega",
  ];
  const span = buildAnnotatedErrorSpan(srcLines, 2, 3, 2, 8);
  assert.strictEqual(span, "2 |   <error>omega</error>", "Goedel-Prover-V2 <error> span rendered");
  const hint = synthesizeApolloDiagnosticHint("omega failed, unsolved goals", "a - b + b = a");
  assert(hint && hint.includes("APOLLO Nat.sub Truncation Hint"), "APOLLO Nat.sub hint synthesized");

  const trickyLean = [
    "-- line comment mentioning sorry and failing tactic",
    "/- outer block /* nested /- inner sorry -/ still comment -/",
    'def msg : String := "string with sorry inside"',
    "theorem broken (n : Nat) : n = n := by",
    "  have h : n = n := by ring_bad",
    "  linarith_bad -- preserve trailing comment",
  ].join("\n");

  const spans = tokenizeLeanCommentsAndStrings(trickyLean);
  assert(spans.some((s) => s.kind === "line_comment"), "detects line comment");
  assert(spans.some((s) => s.kind === "block_comment"), "detects nested block comment");
  assert(spans.some((s) => s.kind === "string"), "detects string literal");

  const { sorrifiedSource, replacedLines } = sorrifyFailingLeafLines(trickyLean, [1, 2, 3, 4, 5, 6]);
  assert.deepStrictEqual(replacedLines, [5, 6], "only leaf code tactic lines 5 and 6 are sorrified");
  assert(sorrifiedSource.includes("have h : n = n := by sorry"), "single-line have RHS sorrified");
  assert(sorrifiedSource.includes("  sorry -- preserve trailing comment"), "leaf tactic sorrified with trailing comment preserved");
  assert(sorrifiedSource.includes('def msg : String := "string with sorry inside"'), "string literal untouched");

  assert(!REPAIR_SOLVER_CASCADE.includes("native_decide"), "native_decide strictly excluded from solver cascade");
  const sub = synthesizeSubLemmaFromGoal("broken", 1, 6, "n : Nat\nh : n > 0\n|- n >= 1");
  assert.strictEqual(sub.name, "broken_subgoal_1");
  assert(sub.statement.includes("lemma broken_subgoal_1 (n : Nat) (h : n > 0) : n >= 1"));
  assert.strictEqual(sub.revertingMacro, "p2m_exact_reverting broken_subgoal_1");
  console.log("  - Question 6 (Goedel <error>, APOLLO lexer sorrifier, solver cascade, Rule G-15): PASS");
}

// 4. Question 7: Grouped-binder hypothesis pruning + WASM single-source proof_fidelity_audit
{
  const hdr = "theorem grouped_test (x : Nat) (h1 h2 : x > 0) (h3 : x < 10) : x > 0";
  const slots = parseTheoremBindersForPruning(hdr);
  assert.strictEqual(slots.length, 4, "parses 4 binder variables across grouped binders");
  const pruned1 = removeHypothesisFromHeader(hdr, "h1");
  assert(pruned1.includes("(h2 : x > 0)"), "removing h1 from (h1 h2 : x > 0) preserves sibling h2");
  assert(!pruned1.includes("h1"), "h1 removed");
  const pruned2 = removeHypothesisFromHeader(pruned1, "h3");
  assert(!pruned2.includes("h3"), "single binder h3 removed cleanly");

  const fidelitySrc = [
    "theorem concrete_vec (x1 x2 x3 x4 : Nat) : x1 = x1 := by",
    "  have h_coll := {x1, x2}",
    "  have h_trunc : x1 - 3 = 2 := by omega",
    "  rfl",
  ].join("\n");
  const fidReport = auditLeanProofFidelity(fidelitySrc);
  const kinds = new Set(fidReport.diagnostics.map((d) => d.kind));
  assert(kinds.has("OVER_CONCRETE_FIXED_ARITY"), "detects OVER_CONCRETE_FIXED_ARITY");
  assert(kinds.has("UNANNOTATED_COLLECTION_LITERAL"), "detects UNANNOTATED_COLLECTION_LITERAL");
  assert(kinds.has("HAVE_SUBGOAL_NAT_TRUNCATION"), "detects HAVE_SUBGOAL_NAT_TRUNCATION");
  assert(Array.isArray(fidReport.wasmDiagnostics), "exposes WASM single-source diagnostics array");
  assert(Array.isArray(fidReport.kernelDiagnostics), "exposes Kernel 37-Law diagnostics array");
  console.log("  - Question 7 (grouped-binder pruning & WASM single-source proof_fidelity_audit): PASS");
}

// 5. Question 8: Rango/CoqPilot BM25 similar_proofs + Reciprocal Rank Fusion
{
  const files = [
    {
      filePath: "Math/Simplex.lean",
      content: [
        "theorem simplex_nonneg (x : Nat) (h : x > 0) : x >= 1 := by",
        "  omega",
        "",
        "theorem simplex_sum_bound (x y : Nat) (hx : x > 0) : x + y >= 1 := by",
        "  have h1 := simplex_nonneg x hx",
        "  omega",
      ].join("\n"),
    },
  ];
  const sim = retrieveSimilarProofsBM25("simplex_nonneg x > 0 omega", files, 5);
  assert(sim.length >= 2, "retrieves similar proofs via BM25");
  assert.strictEqual(sim[0].theoremName, "simplex_nonneg", "top match is simplex_nonneg (boosted by in-pool dependency)");

  const rrf = reciprocalRankFusion(
    [
      [{ id: "A" }, { id: "B" }],
      [{ id: "B" }, { id: "C" }],
    ],
    60
  );
  assert.strictEqual(rrf[0].item.id, "B", "B ranks #1 under Reciprocal Rank Fusion across both lists");
  console.log("  - Question 8 (similar_proofs BM25 & Reciprocal Rank Fusion): PASS");
}

// 6. End-to-End McpServer SOTA Tool Execution
{
  process.env.LEAN_SKIP_LSP_FOR_TEST = "1";
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "lean-sota-test-"));
  const sampleLean = path.join(tmpDir, "Sample.lean");
  fs.writeFileSync(
    sampleLean,
    [
      "theorem sample_thm (a b : Nat) (h1 h2 : a > 0) (h_unused : b > 0) : a >= 1 := by",
      "  have h_step : a >= 1 := by omega",
      "  sorry",
    ].join("\n"),
    "utf-8"
  );

  try {
    const server = new McpServer(tmpDir);

    // 6a. lean_goal with col: 'both'
    const goalBothRaw = await server.executeTool("lean_goal", {
      filePath: sampleLean,
      line: 2,
      col: "both",
    });
    const goalBoth = JSON.parse(goalBothRaw);
    assert(goalBoth.goals_before && goalBoth.goals_after, "col=both returns goals_before and goals_after");
    assert(goalBoth.goal_shape_hash_before && goalBoth.goal_shape_hash_after, "col=both returns goal shape hashes");

    // 6b. lean_multi_attempt across lsp, repl, pantograph + multi-prover (.v, .thy)
    for (const mode of ["lsp", "repl", "pantograph"]) {
      const maRaw = await server.executeTool("lean_multi_attempt", {
        filePath: sampleLean,
        line: 3,
        snippets: ["skip", "omega"],
        mode,
      });
      const ma = JSON.parse(maRaw);
      assert.strictEqual(ma.diskMutated, false, "lean_multi_attempt never mutates disk");
      assert.strictEqual(ma.attemptCount, 2);
      assert.strictEqual(ma.results[0].noOp, true, "skip detected as noOp via goalShapeHash");
      assert.strictEqual(ma.results[1].solved, true, "omega detected as solved");
    }

    const coqRoute = JSON.parse(
      await server.executeTool("lean_multi_attempt", {
        filePath: "Test.v",
        line: 10,
        snippets: ["auto.", "lia."],
      })
    );
    assert.strictEqual(coqRoute.prover, "rocq-coq");
    assert.strictEqual(coqRoute.results.length, 2);

    const isaRoute = JSON.parse(
      await server.executeTool("lean_goal", {
        filePath: "Theory.thy",
        line: 5,
      })
    );
    assert.strictEqual(isaRoute.prover, "isabelle-hol");

    // 6c. lean_repair_proof (including single-line `have h : a - b = 0 := by ...` with minus sign)
    const rep = JSON.parse(
      await server.executeTool("lean_repair_proof", {
        filePath: sampleLean,
        theoremName: "sample_thm",
        errorLines: [3],
      })
    );
    assert.strictEqual(rep.nativeDecideExcluded, true);
    assert(rep.branchRepairs.length >= 1);

    const haveMinusSource = [
      "theorem minus_repair (a b : Nat) (h : a >= b) : a - b >= 0 := by",
      "  have h_sub : a - b = a - b := by bad_tactic -- keep comment",
      "  omega",
    ].join("\n");
    const sorrifiedMinus = sorrifyFailingLeafLines(haveMinusSource, [2]);
    assert(
      sorrifiedMinus.sorrifiedSource.includes("have h_sub : a - b = a - b := by sorry -- keep comment"),
      "sorrifyFailingLeafLines preserves `have` header with `-` in type and replaces only the RHS after `:= by`"
    );

    // 6d. lean_minimal_hypotheses (wildcard tactic cone keeps `h1` & `a`, prunes duplicate `h2` & disjoint `h_unused` & `b`)
    const minHyp = JSON.parse(
      await server.executeTool("lean_minimal_hypotheses", {
        filePath: sampleLean,
        theoremName: "sample_thm",
      })
    );
    assert(minHyp.usedHypotheses.includes("a"), "keeps variable `a` used in return type");
    assert(minHyp.usedHypotheses.includes("h1"), "keeps hypothesis `h1 : a > 0` in active wildcard cone of `a >= 1`");
    assert(minHyp.unusedHypotheses.includes("h2"), "detects duplicate hypothesis `h2 : a > 0` as redundant");
    assert(minHyp.unusedHypotheses.includes("h_unused"), "detects disjoint hypothesis `h_unused : b > 0` as unused");
    assert(minHyp.prunedHeader.includes("(h1 : a > 0)"), "retains `(h1 : a > 0)` after pruning `h2` from grouped binder");
    assert(!minHyp.prunedHeader.includes("h_unused"), "prunes `h_unused` from header");

    // Verify implicit `{...}` and nested-paren binder parsing & pruning
    const complexHeader =
      "theorem complex_binders {x y : Nat} (h1 h2 : (x + 1) > (y - 1)) [Decidable (x = y)] : (x : Nat) = x";
    const parsedComplex = parseTheoremBindersForPruning(complexHeader);
    assert.strictEqual(parsedComplex.length, 4, "parses {x y : Nat} and (h1 h2 : (x + 1) > (y - 1)) without matching return type `(x : Nat)`");
    const prunedImplicit = removeHypothesisFromHeader(complexHeader, "y");
    assert(prunedImplicit.includes("{x : Nat}"), "preserves implicit `{...}` brackets when pruning `y`");
    const prunedNested = removeHypothesisFromHeader(prunedImplicit, "h1");
    assert(prunedNested.includes("(h2 : (x + 1) > (y - 1))"), "handles nested parentheses in binder type when pruning `h1`");

    // 6e. lean_profile_proof with theoremName scoping
    const secondLean = path.join(tmpDir, "MultiThm.lean");
    fs.writeFileSync(
      secondLean,
      [
        "@[to_additive add_custom_thm, simps]",
        "theorem mul_custom_thm (x : Nat) : x = x := by",
        "  rfl",
        "",
        "theorem heavy_thm (x : Nat) : x + 0 = x := by",
        "  aesop",
      ].join("\n"),
      "utf-8"
    );
    const profScoped = JSON.parse(
      await server.executeTool("lean_profile_proof", {
        filePath: secondLean,
        theoremName: "heavy_thm",
      })
    );
    assert.strictEqual(profScoped.totalTacticStepsProfiled, 1, "scopes tactic profiling strictly to `heavy_thm`");
    assert.strictEqual(profScoped.topHotspots[0].category, "search", "identifies `aesop` in `heavy_thm`");
    assert.strictEqual(profScoped.isolatedScratchCopyUsed, true);

    // 6f. lean_skill_dispatch with projectRoot and domain-deltas override merging
    const ovSkillsDir = path.join(tmpDir, "skills-overrides", "skills");
    fs.mkdirSync(ovSkillsDir, { recursive: true });
    fs.writeFileSync(
      path.join(tmpDir, "skills-overrides", "subst_table.json"),
      JSON.stringify({ substitutions: { "Generic Placeholder": "Domain Override Target" } }),
      "utf-8"
    );
    fs.writeFileSync(
      path.join(ovSkillsDir, "alpha-extra.md"),
      "Extra secondary note.",
      "utf-8"
    );
    fs.writeFileSync(
      path.join(ovSkillsDir, "project-domain-deltas.md"),
      "## Domain Delta\nScaled integer arithmetic x100 invariant.",
      "utf-8"
    );
    const skill = JSON.parse(
      await server.executeTool("lean_skill_dispatch", {
        skillOrQuery: "lean-proof",
        role: "prover",
        projectRoot: tmpDir,
      })
    );
    assert.strictEqual(skill.role, "prover");
    assert.strictEqual(skill.projectRoot, tmpDir);
    assert(skill.allowedTools.includes("lean_multi_attempt"));
    assert(skill.allowedTools.includes("lean_file_outline"));
    assert(skill.allowedTools.includes("lean_code_actions"));
    assert(skill.allowedTools.includes("lean_build"));
    assert(
      skill.instructionsExcerpt.includes("project-domain-deltas.md"),
      "prioritizes and merges `*-domain-deltas.md` in skills-overrides/skills/"
    );

    // Verify the five canonical roles' tool coverage, and resolve aliases and pack skills.
    const toolkit = path.join(tmpDir, "skills");
    const registry = path.join(toolkit, "agents", "facets", "registry.json");
    const verificationSkill = path.join(toolkit, "skills", "lean-verification-gate", "SKILL.md");
    const packSkill = path.join(toolkit, "packs", "applied-strategy", "skills", "math-strategy-studio");
    const alias = `lean-enforcement-${path.basename(tmpDir)}`;
    fs.mkdirSync(path.dirname(registry), { recursive: true });
    fs.mkdirSync(path.dirname(verificationSkill), { recursive: true });
    fs.mkdirSync(packSkill, { recursive: true });
    fs.writeFileSync(verificationSkill, "# Lean verification gate\n");
    fs.writeFileSync(path.join(packSkill, "SKILL.md"), "# Math strategy studio\n");
    const dispatchAlias = async () => JSON.parse(
      await server.executeTool("lean_skill_dispatch", {
        skillOrQuery: alias,
        role: "auditor",
        projectRoot: tmpDir,
      })
    );
    const unaliased = await dispatchAlias();
    assert.strictEqual(unaliased.skill, alias);
    assert.strictEqual(unaliased.aliasedFrom, undefined);

    fs.writeFileSync(registry, JSON.stringify({ skill_aliases: { [alias]: "lean-verification-gate" } }));
    const aliasedDispatch = await dispatchAlias();
    assert.strictEqual(aliasedDispatch.skill, "lean-verification-gate", "resolves retired skill alias via registry.json");
    assert.strictEqual(aliasedDispatch.aliasedFrom, alias);
    assert.strictEqual(aliasedDispatch.sourcePath, verificationSkill);

    const packDispatch = JSON.parse(
      await server.executeTool("lean_skill_dispatch", {
        skillOrQuery: "math-strategy-studio",
        role: "specifier",
        projectRoot: tmpDir,
      })
    );
    assert.strictEqual(packDispatch.skill, "math-strategy-studio", "resolves opt-in pack skill via packs/*/skills/");
    assert.ok(packDispatch.sourcePath.endsWith(path.join("packs", "applied-strategy", "skills", "math-strategy-studio", "SKILL.md")));

    const allCoveredTools = new Set();
    for (const rName of ["specifier", "prover", "auditor", "editor", "gardener"]) {
      const rp = JSON.parse(
        await server.executeTool("lean_skill_dispatch", {
          skillOrQuery: "lean-proof",
          role: rName,
          projectRoot: tmpDir,
        })
      );
      for (const t of rp.allowedTools) allCoveredTools.add(t);
    }
    const listedTools = await server.handleMessage({ jsonrpc: "2.0", id: 1, method: "tools/list" });
    const advertisedTools = new Set(listedTools.result.tools.map(({ name }) => name));
    const toolsOutsideCanonicalRoles = new Set([
      "lean_cone_query", "lean_proof_clones", "lean_kernel_whnf_hotspots", "lean_superopt_replay",
    ]);
    assert.deepStrictEqual(allCoveredTools, advertisedTools.difference(toolsOutsideCanonicalRoles));
    assert.deepStrictEqual(advertisedTools.difference(allCoveredTools), toolsOutsideCanonicalRoles);
    assert.strictEqual(allCoveredTools.size, 29, `expected 5 canonical roles to cover all 29 MCP tools, got ${allCoveredTools.size}`);

    // 6g. lean_theorem_preflight
    const preflight = JSON.parse(
      await server.executeTool("lean_theorem_preflight", {
        filePath: sampleLean,
        theoremName: "sample_thm",
        skipCounterexample: true,
      })
    );
    assert.strictEqual(preflight.theoremName, "sample_thm");
    assert(preflight.altProofAdvisor);

    // 6h. lean_search with source='similar_proofs' (directImports resolution) and source='workspace_symbols' (metaprogram lemmas)
    const importedLean = path.join(tmpDir, "ImportedHelper.lean");
    fs.writeFileSync(
      importedLean,
      [
        "theorem imported_omega_helper (a : Nat) (h : a > 0) : a >= 1 := by",
        "  omega",
      ].join("\n"),
      "utf-8"
    );
    const callerLean = path.join(tmpDir, "Caller.lean");
    fs.writeFileSync(
      callerLean,
      [
        "import ImportedHelper",
        "theorem caller_thm (a : Nat) (h : a > 0) : a >= 1 := by",
        "  sorry",
      ].join("\n"),
      "utf-8"
    );
    const simSummary = await server.executeTool("lean_search", {
      query: "imported_omega_helper Nat omega",
      source: "similar_proofs",
      filePath: callerLean,
      detail: "summary",
    });
    assert(
      simSummary.includes("imported_omega_helper"),
      "similar_proofs resolves imported modules (`import ImportedHelper`) and retrieves matching proofs"
    );

    const wsSymbolsRaw = await server.executeTool("lean_search", {
      query: "add_custom_thm",
      source: "workspace_symbols",
      detail: "full",
    });
    const wsSymbols = JSON.parse(wsSymbolsRaw);
    assert(
      wsSymbols.results.some((r) => r.item.id === "add_custom_thm"),
      "workspace_symbols indexes @[to_additive] metaprogram-generated lemma names"
    );

    // 6i. lean_metrics(action: "kernel_audit") exposes wasmDiagnostics & kernelDiagnostics
    const kernelLean = path.join(tmpDir, "KernelSample.lean");
    fs.writeFileSync(
      kernelLean,
      [
        "def fastDiv (x : Nat) : Nat := x / 64",
        "theorem kernel_echo (a : Nat) (h : a > 5) : a > 5 := by",
        "  exact h",
      ].join("\n"),
      "utf-8"
    );
    const kernelAuditJson = JSON.parse(
      await server.executeTool("lean_metrics", {
        action: "kernel_audit",
        target: kernelLean,
        format: "json",
      })
    );
    assert(Array.isArray(kernelAuditJson.wasmDiagnostics), "kernel_audit JSON includes wasmDiagnostics array");
    assert(Array.isArray(kernelAuditJson.kernelDiagnostics), "kernel_audit JSON includes kernelDiagnostics array");
    assert(
      kernelAuditJson.kernelDiagnostics.some((d) => d.code === "KERNEL-LAW-14"),
      "kernel_audit exposes KERNEL-LAW-14 diagnostics from lean_analyzer.wasm"
    );

    console.log("  - End-to-End McpServer SOTA Tools (6 tools + hybrid search + multi-prover + Kernel WASM): PASS");
  } finally {
    delete process.env.LEAN_SKIP_LSP_FOR_TEST;
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

// 7. Mocked $/lean/plainGoal lean_multi_attempt live LSP branch (null, "no goals", no-op)
{
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "lean-plain-goal-ma-"));
  fs.writeFileSync(path.join(tmpDir, "lakefile.toml"), 'name = "demo"\n', "utf-8");
  const leanFile = path.join(tmpDir, "Demo.lean");
  fs.writeFileSync(
    leanFile,
    [
      "theorem demo (x : Nat) : x = x := by",
      "  sorry",
    ].join("\n"),
    "utf-8"
  );
  const manager = new FileWorkerManager(tmpDir);
  try {
    const uri = "file://" + leanFile;
    const session = {
      leanRoot: tmpDir,
      child: { exitCode: null, kill() {} },
      openFiles: new Map([[leanFile, { version: 1, hash: "h1" }]]),
      diagnostics: new Map([[uri, { version: 1, diags: [], ts: Date.now() }]]),
      progress: new Map([[uri, { version: 1, pending: 0, ts: Date.now() }]]),
    };
    manager["sessions"].set(tmpDir, session);
    manager["ensureSession"] = async () => session;
    manager["syncDocument"] = () => uri;
    manager["sendNotification"] = () => {};

    let responses = [];
    manager["sendRequest"] = async (_session, method) => {
      assert.strictEqual(method, "$/lean/plainGoal");
      return responses.shift() ?? null;
    };

    // Case 1: null before and null after -> UNAVAILABLE, never SOLVED, never noOp
    responses = [null, null];
    const nullCase = JSON.parse(
      await manager.multiAttempt({ filePath: leanFile, line: 2, snippets: ["skip"], mode: "lsp" })
    );
    assert.strictEqual(nullCase.results[0].goalBefore, "");
    assert.strictEqual(nullCase.results[0].goalAfter, "");
    assert.strictEqual(nullCase.results[0].goalShapeHashBefore, "UNAVAILABLE");
    assert.strictEqual(nullCase.results[0].goalShapeHashAfter, "UNAVAILABLE");
    assert.strictEqual(nullCase.results[0].solved, false);
    assert.strictEqual(nullCase.results[0].noOp, false);

    // Case 2: active goal -> "no goals" & empty goals array vs same goal vs null after
    responses = [
      { rendered: "x : Nat\n|- x = x" },
      { rendered: "no goals" },
      { goals: [] },
      { rendered: "x : Nat\n|- x = x" },
      null,
    ];
    const mixedCase = JSON.parse(
      await manager.multiAttempt({
        filePath: leanFile,
        line: 2,
        snippets: ["rfl", "exact rfl", "skip", "broken_rpc"],
        mode: "lsp",
      })
    );
    assert.strictEqual(mixedCase.results[0].solved, true);
    assert.strictEqual(mixedCase.results[0].goalShapeHashAfter, "SOLVED");
    assert.strictEqual(mixedCase.results[0].goalAfter, "no goals");
    assert.strictEqual(mixedCase.results[0].noOp, false);

    assert.strictEqual(mixedCase.results[1].solved, true);
    assert.strictEqual(mixedCase.results[1].goalShapeHashAfter, "SOLVED");
    assert.strictEqual(mixedCase.results[1].goalAfter, "no goals");
    assert.strictEqual(mixedCase.results[1].noOp, false);

    assert.strictEqual(mixedCase.results[2].solved, false);
    assert.strictEqual(mixedCase.results[2].noOp, true);

    assert.strictEqual(mixedCase.results[3].solved, false);
    assert.strictEqual(mixedCase.results[3].goalShapeHashAfter, "UNAVAILABLE");
    assert.strictEqual(mixedCase.results[3].goalAfter, "");
    assert.strictEqual(mixedCase.results[3].noOp, false);

    console.log("  - Mocked $/lean/plainGoal lean_multi_attempt (UNAVAILABLE/SOLVED/noOp): PASS");
  } finally {
    manager.dispose();
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

console.log("All SOTA Upgrades tests PASSED!");
