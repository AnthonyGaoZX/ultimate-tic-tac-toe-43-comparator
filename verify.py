"""Rebuild the challenge and solution in a fresh Linux sandbox. Python 3.10+."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
SOURCE = 'https://github.com/AnthonyGaoZX/ultimate-tic-tac-toe-43-proof.git'
REVISION = '7bc173db0c11b2ac9ddb972bf2a33eae36f8e206'
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
KERNELS = {'Lean default', 'Lean paranoid', 'nanoda', 'lean4lean', 'con-leche', 'con-ron'}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def prepare(work, source):
    if source is None:
        source = work.parent / 'source'
        subprocess.run(['git', 'init', '-q', str(source)], check=True)
        subprocess.run(['git', '-C', str(source), '-c', 'credential.helper=',
                        'fetch', '-q', '--depth=1', SOURCE, REVISION], check=True)
    work.mkdir()
    files = json.loads((ROOT / 'inputs.json').read_bytes())
    for path, digest in files.items():
        require(re.fullmatch(r'(Triples/\w+\.lean|Triples\.lean|VisitControl\.lean|lean-toolchain)', path),
                'unexpected source path')
        data = subprocess.check_output(['git', '-C', str(source), 'show', REVISION + ':lean/' + path])
        require(hashlib.sha256(data).hexdigest() == digest, 'source mismatch in ' + path)
        dest = work / path
        dest.parent.mkdir(exist_ok=True)
        dest.write_bytes(data)
    require((work / 'lean-toolchain').read_bytes() == (ROOT / 'lean-toolchain').read_bytes(), 'toolchain')
    for p in ['Challenge.lean', 'Solution.lean', 'lakefile.toml', 'lake-manifest.json', 'comparator.json']:
        (work / p).write_bytes((ROOT / p).read_bytes())
    require(not (work / '.lake').exists(), 'expected a clean project')
    ch = (work / 'Challenge.lean').read_text('utf-8')
    sol = (work / 'Solution.lean').read_text('utf-8')
    require(re.findall(r'^import .*', ch, re.M) == ['import Init'], 'challenge imports')
    require(re.findall(r'^import .*', sol, re.M) == ['import Triples'], 'solution imports')
    require(not re.search(r'\b(sorry|admit|axiom|native_decide)\b', sol), 'unexpected solution token')
    cfg = json.loads((work / 'comparator.json').read_bytes())
    names = ['Paper.' + s for s in re.findall(r'^theorem (\w+)', ch, re.M)]
    require(names == cfg['theorem_names'] and names and len(set(names)) == len(names), 'theorem selection')
    require(len(names) == ch.count(':= by sorry'), 'challenge holes')
    require(cfg == dict(challenge_module='Challenge', solution_module='Solution',
                        theorem_names=names, permitted_axioms=cfg['permitted_axioms'])
            and set(cfg['permitted_axioms']) == AXIOMS, 'unexpected config')
    print('Checked', len(files), 'pinned inputs from', REVISION, flush=True)
    return names


def check_report(report, names):
    require(report['judgement'] == 'accepted', 'rejected')
    r = report['report']
    require(r['config']['theorem_names'] == names, 'theorem names')
    require(set(r['config']['permitted_axioms']) == AXIOMS, 'axioms')
    require(not r['config'].get('definition_names'), 'definition holes')
    require(r['config']['challenge_module'] == 'Challenge' and
            r['config']['solution_module'] == 'Solution', 'module names')
    for stage in ['resolve_dependencies','build_challenge','build_solution','export_challenge',
                  'export_solution','compare_statements','check_axioms']:
        require(r[stage]['judgement'] == 'success', stage)
    require(set(r['kernel_reports']) == KERNELS, 'kernel list')
    for key, val in r['kernel_reports'].items():
        require(val['judgement'] == 'success', key)


def mutate(work, mode):
    if mode == 'deadline':
        path = work / 'Challenge.lean'
        src = path.read_text('utf-8')
        original = 'exactTime ordinary 43'
        require(src.count(original) == 1, 'expected a unique deadline')
        changed = src.replace(original, 'exactTime ordinary 41')
    else:
        require(mode == 'missing', 'unknown control')
        path = work / 'Solution.lean'
        src = path.read_text('utf-8')
        goal = 'theorem usual : exactTime ordinary 43'
        require(src.count(goal) == 1, 'expected one main theorem')
        start = src.index(' := by\n', src.index(goal))
        stop = src.index('\nend\nend Paper', start)
        changed = src[:start] + ' := by sorry\n' + src[stop:]
    path.write_bytes(changed.encode('utf-8'))


def expect_rejection(mode, code, report):
    require(code == 1 and report['judgement'] == 'failure', 'control was not rejected')
    r = report['report']
    for stage in ['resolve_dependencies','build_challenge','build_solution','export_challenge','export_solution']:
        require(r[stage]['judgement'] == 'success', 'control failed before comparison: ' + stage)
    stage = 'compare_statements' if mode == 'deadline' else 'check_axioms'
    require(r[stage]['judgement'] == 'failure', 'incorrect rejection stage')
    if mode == 'missing':
        require(r['compare_statements']['judgement'] == 'success', 'control changed the statement')
    error = r[stage]['output']['str']['string']
    require(('Paper.usual' if mode == 'deadline' else 'sorryAx') in error, error)
    print('PASS negative control', mode, stage, error, flush=True)


def main():
    require(sys.platform.startswith('linux'), 'Use Linux with bubblewrap and Lean 4.37.0')
    with tempfile.TemporaryDirectory(prefix='uttt-') as tmp:
        work = Path(tmp) / 'project'
        names = prepare(work, None)
        version = subprocess.check_output(['lake', '--version'], cwd=work, text=True)
        print(version.strip(), flush=True)
        require('Lean version 4.37.0' in version, 'wrong Lean version')
        p = subprocess.run(['lake','comparator','--paranoid','--json'], cwd=work, stdout=subprocess.PIPE)
        dest = ROOT / 'report.json'
        dest.write_bytes(p.stdout)
        print(p.stdout.decode('utf-8', errors='replace'), flush=True)
        p.check_returncode()
        report = json.loads(p.stdout)
        require(report['sandboxed'] is True, 'sandbox required')
        check_report(report, names)
        print('PASS', len(names), 'statements,', len(KERNELS), 'kernel checks, sandbox enabled')

        if sys.argv[1:] == ['--controls']:
            for mode in ['deadline', 'missing']:
                test = Path(tmp) / mode
                require(prepare(test, Path(tmp) / 'source') == names, 'changed inputs')
                mutate(test, mode)
                proc = subprocess.run(['lake','comparator','--json'], cwd=test, stdout=subprocess.PIPE)
                result = json.loads(proc.stdout)
                require(result['sandboxed'] is True, 'control must be sandboxed')
                expect_rejection(mode, proc.returncode, result)


if __name__ == '__main__':
    main()
