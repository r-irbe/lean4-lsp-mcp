"""Record additive review evidence; never update the sealed checkpoint."""
import hashlib
import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LENS = ROOT.parent / 'pi-lens'
OUT = ROOT / '.remediation-831'

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def git(repo, *args):
    return subprocess.check_output(['git', '-C', str(repo), *args])

prior = json.loads((ROOT / '.repair-evidence/source-manifest.json').read_text())
sealed = json.loads((OUT / 'sealed-checkpoint.json').read_text())
seal_checks = {name: digest(Path(name)) == row['sha256'] for name, row in sealed.items()}
assert all(seal_checks.values()), 'sealed evidence changed: STOP'
artifact_checks = {name: digest(ROOT / name) == value for name, value in prior['artifactHashes'].items()}
assert all(artifact_checks.values()), 'historical root packet changed: STOP'
mutations = json.loads((OUT / 'mutations-final/checkpoint.json').read_text())
source_checks = {name: digest(Path(name)) == value for name, value in mutations['sourceBaseline'].items()}
generated_checks = {name: digest(Path(name)) == value for name, value in mutations['generatedBaseline'].items()}
f1 = json.loads((OUT / 'mutations-attempt-2/checkpoint.json').read_text())
f1_source_checks = {name: digest(Path(name)) == value for name, value in f1['sourceBaseline'].items()}
assert all(source_checks.values()) and all(generated_checks.values()) and all(f1_source_checks.values())
assert mutations['status'] == 'restored-and-green' and len(mutations['results']) == 4
assert len(f1['results']) == 2

extras = {
 'lean-lsp-mcp': ['tests/test_ffi_admission.mjs'],
 'pi-lens': ['clients/config-resolve.ts', 'tests/clients/dispatch/runners/cpp-check-review831.test.ts', '.changelog/fix-review831-context-admission.md'],
}
result = {
 'status': 'isolated-review831-remediation; independent re-review required; NO ADOPTION',
 'sealedCheckpointVerification': {'checkedFiles': len(sealed), 'allUnchanged': all(seal_checks.values()), 'oldRootArtifactsUnchanged': artifact_checks},
 'sourceOnlyMutationVariance': {'standardMutateMjsRun': False, 'acceptedMutants': 6, 'intendedCallerWitnesses': 7, 'F1Checkpoint': str(OUT / 'mutations-attempt-2/checkpoint.json'), 'remainingCheckpoint': str(OUT / 'mutations-final/checkpoint.json'), 'attempt2F2Accepted': False, 'finalProductionMatchesF1Baseline': all(f1_source_checks.values()), 'restoredSourceAndGenerated': all(source_checks.values()) and all(generated_checks.values())},
 'repositories': {},
 'freshValidation': {'mcpCompile': 'PASS', 'mcpSelectedTests': '21/21 PASS, no skips', 'piProductionCompile': 'PASS', 'piNarrowChangedTestsTypes': 'PASS', 'piRelatedTests': '12 suites; 290/290 PASS; standard generated freshness enabled', 'piFullRootTypes': 'FAIL; missing fast-check/inferred-any and unchanged SDK-test createToolContext', 'piHistoricalExpandedToolCwd': 'qualified historical failure, preserved/unfixed, not part of 290 selection', 'formatting': 'PASS', 'mandatoryIndependentReview': 'PENDING', 'reviewerHistoricalExecutionPolicyCheck': 'UNRUN; not promoted by writer'},
 'canonicalReadOnlyProof': {},
 'noInstallNetworkCommitPushOrAdoption': True,
}
for name, repo in [('lean-lsp-mcp', ROOT), ('pi-lens', LENS)]:
    old = prior['repositories'][name]
    paths = sorted(set(old['sourceFiles']) | set(extras[name]))
    tracked = set(git(repo, 'ls-files', '--', *paths).decode().splitlines())
    patch = git(repo, 'diff', '--no-ext-diff', 'HEAD', '--', *paths)
    for rel in paths:
        if rel not in tracked:
            run = subprocess.run(['git', '-C', str(repo), 'diff', '--no-ext-diff', '--no-index', '--', '/dev/null', rel], capture_output=True)
            assert run.returncode in (0, 1)
            patch += run.stdout
    patch_path = OUT / (name + '-cumulative-source.patch')
    patch_path.write_bytes(patch)
    changes = {}
    for rel in paths:
        before = old['sourceFiles'].get(rel)
        if before is None and rel in tracked:
            before = hashlib.sha256(git(repo, 'show', 'HEAD:' + rel)).hexdigest()
        current = digest(repo / rel)
        if current != before:
            changes[rel] = {'priorReviewOrUnchangedBaseSHA256': before, 'currentSHA256': current}
    staged = git(repo, 'diff', '--cached', '--name-only').decode().splitlines()
    assert not staged
    assert git(repo, 'diff', '--check') == b''
    twins = sorted(set(old['generatedTwins']) | ({'clients/config-resolve.js'} if repo == LENS else set()))
    result['repositories'][name] = {
      'worktree': str(repo), 'baseHEAD': git(repo, 'rev-parse', 'HEAD').decode().strip(),
      'remediationChanges': changes, 'cumulativeSourceFiles': {rel: digest(repo / rel) for rel in paths},
      'cumulativePatch': str(patch_path), 'cumulativePatchSHA256': digest(patch_path),
      'generatedTwins': {rel: digest(repo / rel) for rel in twins}, 'stagedFiles': staged,
      'nodeModulesSymlink': str((repo / 'node_modules').resolve()),
    }
    canonical = Path(prior['canonicalReadOnlyProof'][name]['path'])
    proof = {'path': str(canonical), 'HEAD': git(canonical, 'rev-parse', 'HEAD').decode().strip(), 'status': git(canonical, 'status', '--short').decode().splitlines()}
    oldproof = prior['canonicalReadOnlyProof'][name]
    if name == 'lean-lsp-mcp':
        proof['indexSourceSHA256'] = digest(canonical / 'src/index.ts')
        proof['inheritedIndexPatchSHA256'] = hashlib.sha256(git(canonical, 'diff', '--', 'src/index.ts')).hexdigest()
        proof['inheritedPatchCopied'] = False
    proof['matchesPriorRecordedIdentity'] = all(proof[k] == oldproof[k] for k in ['HEAD', 'status'] + (['indexSourceSHA256', 'inheritedIndexPatchSHA256'] if name == 'lean-lsp-mcp' else []))
    assert proof['matchesPriorRecordedIdentity'], 'canonical identity changed; STOP'
    result['canonicalReadOnlyProof'][name] = proof
result['noStagedFiles'] = True
result['reviewInput'] = {'path': '/home/radu/.pi/agent/sessions/--home-radu-code-sair--/subagent-artifacts/831b068f-e0b7-4228-be61-61ca97f2b6e8_reviewer_output.md'}
result['reviewInput']['sha256'] = digest(Path(result['reviewInput']['path']))
# Hash only bounded evidence, never homes/tmp runtime data or config values.
evidence = [ROOT / 'REMEDIATION-831.md']
for repo in [ROOT, LENS]:
    folder = repo / '.remediation-831'
    evidence += [p for p in folder.iterdir() if p.is_file() and p.name != 'manifest.json']
for sub in ['mutations', 'mutations-attempt-2', 'mutations-final']:
    evidence += [p for p in (OUT / sub).iterdir() if p.is_file()]
result['newEvidenceHashes'] = {str(p): digest(p) for p in sorted(evidence)}
(OUT / 'manifest.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({'sealedFilesUnchanged': len(sealed), 'remediationChangedFiles': {k: list(v['remediationChanges']) for k,v in result['repositories'].items()}, 'manifestSHA256': digest(OUT / 'manifest.json'), 'noStagedFiles': True, 'canonicalIdentitiesUnchanged': True}, indent=2))
