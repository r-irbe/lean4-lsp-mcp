"""Approved bounded source-only mutation evidence; not scripts/mutate.mjs.
No shared dependency writes or hand-edited generated JS. Each child has its own
process group, foreground log, timeout, and exact source/hash restore checkpoint.
"""
import hashlib
import json
import os
import signal
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LENS = ROOT.parent / 'pi-lens'
OUT = ROOT / '.repair-evidence' / 'mutations-attempt-3'
OUT.mkdir(exist_ok=True)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def command(cwd, args, label, timeout=90):
    env = dict(os.environ, HOME=str(cwd / '.probe-home'), TMPDIR=str(cwd / '.repair-evidence' / 'tmp'), PI_LENS_TEST_MAX_WORKERS='6')
    (cwd / '.probe-home').mkdir(exist_ok=True)
    (cwd / '.repair-evidence' / 'tmp').mkdir(exist_ok=True)
    log = OUT / (label + '.log')
    with log.open('w') as stream:
        child = subprocess.Popen(args, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT, start_new_session=True)
        try:
            return child.wait(timeout=timeout), log
        except BaseException:
            os.killpg(child.pid, signal.SIGTERM)
            try:
                child.wait(timeout=5)
            except subprocess.TimeoutExpired:
                os.killpg(child.pid, signal.SIGKILL)
                child.wait()
            raise

def build(cwd, label):
    args = ['node', 'node_modules/typescript/bin/tsc']
    if cwd == LENS:
        args += ['--project', '.repair-evidence/tsconfig.in-place.json']
    return command(cwd, args, label)

def test_args(cwd):
    if cwd == ROOT:
        return ['node', '--experimental-strip-types', '--test', 'tests/test_lean_environment.mjs']
    return ['node', 'node_modules/vitest/vitest.mjs', 'run', 'tests/clients/lsp/lean-server.test.ts', 'tests/clients/dispatch/runners/cpp-check-lean-context.test.ts', '--configLoader', 'runner', '--cache=false']

# Each row removes or substitutes one approved environment-identity decision.
mutants = [
    ('nearest-root', ROOT, 'src/project_root.ts', 'walkUp(start, [...LAKE_ROOT_MARKERS, ...TOOLCHAIN_MARKERS], ceiling)', 'walkUp(start, LAKE_ROOT_MARKERS, ceiling) || walkUp(start, TOOLCHAIN_MARKERS, ceiling)', 'nested toolchain boundary resolves consistently'),
    ('session-context-reuse', ROOT, 'src/index.ts', 'session.environmentFingerprint === environmentFingerprint', 'session.environmentFingerprint === session.environmentFingerprint', 'session pin A/B/A and late exit'),
    ('version-admission', LENS, 'clients/lean-context.ts', 'observed !== context.targetVersion', '(observed !== context.targetVersion && false)', 'loads a trusted typed Lean context into the registered producer without global module roots'),
    ('target-include-plan', LENS, 'clients/lean-context.ts', 'return [`-I${path.join(prefix, "include")}`];', 'return [`-I${path.join(cwd, "include")}`];', 'uses only the admitted A/B/A target includes and preserves genuine C errors'),
    ('registry-trust', LENS, 'clients/lsp/config.ts', '(source) => !executableAllowed(source, trust),', '(source) => !executableAllowed(source, trust) && false,', 'refuses project Lean context under untrusted or unknown pi trust without falling back to ambient Lake'),
    ('rejected-context-presence', LENS, 'clients/lsp/config.ts', 'return lean !== undefined && Object.hasOwn(lean, "leanContext");', 'return lean !== undefined && Object.hasOwn(lean, "leanContext") && false;', 'does not fall back to ambient Lake when the schema rejects an explicitly requested context'),
    ('generated-context-gate', LENS, 'clients/dispatch/runners/cpp-check.ts', 'if (beginsWithLeanRuntimeInclude(content)) {', 'if (beginsWithLeanRuntimeInclude(content.slice(1))) {', 'reports actionable environment-unavailable rather than a target source error without context'),
]

# Attempts 1/2 remain untouched; only the one approved runtime-valid retry runs.
mutants = mutants[-1:]
attempt1 = json.loads((ROOT / '.repair-evidence/mutations-attempt-2/baseline.json').read_text())
restored = {p: {'expected': digest, 'actual': sha(Path(p).read_bytes())} for group in ['sources', 'generated'] for p, digest in attempt1[group].items()}
assert all(row['expected'] == row['actual'] for row in restored.values())
(OUT / 'attempt-2-restore-verification.json').write_text(json.dumps(restored, indent=2) + '\n')
sources = {(cwd / name) for _, cwd, name, *_ in mutants}
originals = {p: p.read_bytes() for p in sources}
twins = [ROOT / 'dist/index.js', ROOT / 'dist/project_root.js', LENS / 'clients/lean-context.js', LENS / 'clients/lsp/config.js', LENS / 'clients/dispatch/runners/cpp-check.js']
for cwd in [ROOT, LENS]:
    result, log = build(cwd, 'baseline-build-' + cwd.name)
    if result:
        raise RuntimeError(f'baseline build failed: {log}')
generated = {str(p): sha(p.read_bytes()) for p in twins}
(OUT / 'baseline.json').write_text(json.dumps({'sources': {str(p): sha(v) for p, v in originals.items()}, 'generated': generated}, indent=2) + '\n')
for p, data in originals.items():
    (OUT / (p.parent.name + '-' + p.name + '.original')).write_bytes(data)
results = []
checkpoint = {'status': 'running', 'activeMutation': None}

def save():
    (OUT / 'checkpoint.json').write_text(json.dumps(checkpoint, indent=2) + '\n')

try:
    for name, cwd, file, old, new, expected in mutants:
        p = cwd / file
        original = originals[p]
        text = original.decode()
        assert text.count(old) == 1, (name, 'mutation target not unique')
        changed = text.replace(old, new).encode()
        checkpoint.update(activeMutation=name, originalSourceHash=sha(original), mutatedSourceHash=sha(changed))
        save()
        p.write_bytes(changed)
        try:
            code, log = build(cwd, name + '-build')
            if code:
                raise RuntimeError(f'{name}: COMPILE FAILURE, not killed: {log}')
            code, log = command(cwd, test_args(cwd), name + '-tests')
            output = log.read_text()
            prefix = 'not ok' if cwd == ROOT else 'FAIL'
            intended = any(line.lstrip().startswith(prefix) and line.rstrip().endswith(expected) for line in output.splitlines())
            assertion = 'AssertionError:' in output or 'ERR_ASSERTION' in output
            killed = code != 0 and intended and assertion and 'TypeError:' not in output
            results.append({'name': name, 'source': str(p), 'compileExit': 0, 'testExit': code, 'result': 'killed' if killed else 'survived-or-invalid', 'intendedWitness': expected, 'transcript': str(log)})
            if not killed:
                raise RuntimeError(f'{name}: missing intended mutation kill: {log}')
        finally:
            if sha(p.read_bytes()) != sha(changed):
                raise RuntimeError(f'{name}: source changed concurrently; refusing restore')
            p.write_bytes(original)
            code, log = build(cwd, name + '-restore-build')
            if code:
                raise RuntimeError(f'{name}: restore regeneration failed: {log}')
            assert sha(p.read_bytes()) == sha(original)
    for cwd in [ROOT, LENS]:
        code, log = command(cwd, test_args(cwd), 'restored-tests-' + cwd.name)
        if code:
            raise RuntimeError(f'unmutated test failure: {log}')
    assert all(sha(p.read_bytes()) == sha(data) for p, data in originals.items())
    assert all(sha(Path(p).read_bytes()) == digest for p, digest in generated.items())
    checkpoint.update(status='restored-and-green', activeMutation=None, sourceHashesVerified=True, generatedHashesVerified=True)
except BaseException as error:
    checkpoint.update(status='exception-stop-no-promotion', error=str(error))
    raise
finally:
    checkpoint['results'] = results
    save()
print(json.dumps(checkpoint, indent=2))
