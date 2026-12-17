"""Bounded review-831 guard proof. Source only; restore exact bytes and regenerate.
Prior campaign evidence is sealed and is not counted for this source version.
"""
import hashlib
import json
import os
import signal
import subprocess
from pathlib import Path

MCP = Path(__file__).resolve().parents[1]
LENS = MCP.parent / 'pi-lens'
OUT = MCP / '.remediation-831/mutations-final'
OUT.mkdir(exist_ok=True)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def stop(signum, _frame):
    raise InterruptedError(f'cancelled by signal {signum}')

signal.signal(signal.SIGTERM, stop)

def run(cwd, args, label):
    env = dict(os.environ, HOME=str(cwd / '.remediation-831/home'), TMPDIR=str(cwd / '.remediation-831/tmp'), PI_LENS_TEST_MAX_WORKERS='6')
    with (OUT / (label + '.log')).open('w') as stream:
        child = subprocess.Popen(args, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT, start_new_session=True)
        try:
            return child.wait(timeout=100)
        except BaseException:
            os.killpg(child.pid, signal.SIGTERM)
            try:
                child.wait(timeout=5)
            except subprocess.TimeoutExpired:
                os.killpg(child.pid, signal.SIGKILL)
                child.wait()
            raise

def build(repo, label):
    args = ['node', 'node_modules/typescript/bin/tsc']
    if repo == LENS:
        args += ['--project', '.remediation-831/tsconfig.in-place.json']
    return run(repo, args, label)

def tests(repo):
    if repo == MCP:
        return ['node', '--experimental-strip-types', '--test', '--test-reporter=tap', 'tests/test_ffi_admission.mjs']
    return ['node', 'node_modules/vitest/vitest.mjs', 'run', 'tests/clients/dispatch/runners/cpp-check-review831.test.ts', '--configLoader', 'runner', '--cache=false']

mcp_file = MCP / 'src/index.ts'
root_file = MCP / 'src/project_root.ts'
ctx_file = LENS / 'clients/lean-context.ts'
resolver = LENS / 'clients/config-resolve.ts'
cpp = LENS / 'clients/dispatch/runners/cpp-check.ts'
mutants = [
    ('F1-default-admission', [(mcp_file, 'if (!this.leanContext) throw new Error("environment_unavailable: FFI executable context requires trusted host constructor admission before any probe");', 'if (!this.leanContext) return validateLeanContext(value);')], {MCP: 'wire FFI rejects project executable before any probe without host admission'}),
    ('F1-exact-context', [(mcp_file, 'JSON.stringify(context) !== JSON.stringify(this.leanContext)', '(JSON.stringify(context) !== JSON.stringify(this.leanContext) && context.compilerPath !== this.leanContext.compilerPath)')], {MCP: 'wire FFI uses only exact constructor-admitted context, distinct from exec privilege'}),
    ('F2-premerge-integrity', [(resolver, 'effectiveLeanContextRejection(sources)', 'effectiveLeanContextRejection([])')], {LENS: 'refuses effective malformed whole contribution in both registered LSP and CPP rather than global A'}),
    ('F3-null-native-path', [(cpp, 'beginsWithLeanRuntimeInclude(content ?? "")', 'beginsWithLeanRuntimeInclude(content ?? "#include <lean/lean.h>")')], {LENS: 'preserves the native unreadable-file verdict from real file provider null through FactStore to CPP'}),
    ('F4-direct-compiler-policy', [(root_file, 'compilerPath !== path.resolve(record.compilerPath)', 'compilerPath !== path.resolve(record.compilerPath) && compilerPath.length === 0'), (ctx_file, 'compilerPath !== path.resolve(record.compilerPath)', 'compilerPath !== path.resolve(record.compilerPath) && compilerPath.length === 0')], {MCP: 'compiler admission is idempotent and rejects argv0-changing symlinks at first admission', LENS: 'rejects compiler symlinks before registry probes rather than erase argv0'}),
    ('F5-paired-header', [(cpp, r'(?:<lean\/lean\.h>|"lean\/lean\.h")', r'[<"]lean\/lean\.h[>"]')], {LENS: 'keeps malformed or commented directive on native source-error path: ' + json.dumps('#include <lean/lean.h"\nint bad = ;')}),
]
# Final approved retry: prior two F1 kills remain in attempt-2, unchanged.
mutants = mutants[2:]
prior = json.loads((MCP / '.remediation-831/mutations-attempt-2/checkpoint.json').read_text())
verified = {name: sha(Path(name).read_bytes()) == digest for group in ['sourceBaseline', 'generatedBaseline'] for name, digest in prior[group].items()}
assert all(verified.values())
(OUT / 'attempt-2-restoration.json').write_text(json.dumps(verified, indent=2) + '\n')
originals = {p: p.read_bytes() for _, changes, _ in mutants for p, _, _ in changes}
for p, data in originals.items():
    (OUT / (p.parent.name + '-' + p.name + '.original')).write_bytes(data)
for repo in [MCP, LENS]:
    assert build(repo, 'baseline-build-' + repo.name) == 0
js = [MCP / 'dist/index.js', MCP / 'dist/project_root.js', LENS / 'clients/config-resolve.js', LENS / 'clients/lean-context.js', LENS / 'clients/dispatch/runners/cpp-check.js', LENS / 'clients/lsp/config.js']
generated = {str(p): sha(p.read_bytes()) for p in js}
state = {'status': 'running', 'sourceBaseline': {str(p): sha(b) for p, b in originals.items()}, 'generatedBaseline': generated, 'results': []}

def save():
    (OUT / 'checkpoint.json').write_text(json.dumps(state, indent=2) + '\n')

save()
try:
    for name, changes, witnesses in mutants:
        applied = []
        expected = {}
        state['activeMutation'] = name
        save()
        try:
            for p, before, after in changes:
                text = originals[p].decode()
                assert text.count(before) == 1, (name, 'target not unique')
                data = text.replace(before, after).encode()
                expected[p] = sha(data)
                p.write_bytes(data)
                applied.append(p)
            verdict = {'name': name, 'mutatedHashes': {str(p): h for p, h in expected.items()}, 'witnesses': []}
            for repo, title in witnesses.items():
                code = build(repo, name + '-build-' + repo.name)
                assert code == 0, (name, 'compile-invalid, not a kill')
                code = run(repo, tests(repo), name + '-tests-' + repo.name)
                log = OUT / (name + '-tests-' + repo.name + '.log')
                text = log.read_text()
                prefix = 'not ok' if repo == MCP else 'FAIL'
                intended = any(line.lstrip().startswith(prefix) and line.rstrip().endswith(title) for line in text.splitlines())
                assert code != 0 and intended and ('AssertionError' in text or 'ERR_ASSERTION' in text) and 'TypeError:' not in text, (name, 'survived or wrong failure')
                verdict['witnesses'].append({'repo': repo.name, 'compileExit': 0, 'testExit': code, 'exactTest': title, 'testCommand': tests(repo), 'log': str(log), 'result': 'intended-kill'})
            state['results'].append(verdict)
        finally:
            for p in applied:
                assert sha(p.read_bytes()) == expected[p], 'source changed concurrently; refusing restore'
                p.write_bytes(originals[p])
            for repo in witnesses:
                assert build(repo, name + '-restore-' + repo.name) == 0
            assert all(sha(p.read_bytes()) == sha(b) for p, b in originals.items())
            assert all(sha(Path(p).read_bytes()) == h for p, h in generated.items())
            save()
    for repo in [MCP, LENS]:
        assert run(repo, tests(repo), 'final-unmutated-' + repo.name) == 0
    state.update(status='restored-and-green', activeMutation=None, sourceAndGeneratedHashesVerified=True)
except BaseException as error:
    state.update(status='exception-stop-no-promotion', error=str(error))
    raise
finally:
    save()
print(json.dumps(state, indent=2))
