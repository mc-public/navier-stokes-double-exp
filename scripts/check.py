"""Rebuild and check the current milestone. Not a certificate of statement faithfulness."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
META = json.loads((ROOT / 'formalization.json').read_text(encoding='utf-8'))
STATUS = META['status']
# The only external input is a theorem argument, never a proof or a project axiom.
EXTERNAL = {'1.2': ['DoubleExp.Continuation']}
PROOF_MARKER = re.compile(r'\b(sorry|admit|sorryAx|axiom|native_decide|implemented_by)\b')


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def check_graph():
    graph = json.loads((ROOT / META['graph']).read_text(encoding='utf-8'))
    seen = set()
    numbered = {}
    for node in graph['nodes']:
        key = node['id']
        require(key not in seen and set(node['deps']) <= seen, f'Invalid dependency: {key}')
        seen.add(key)
        if node['status'] != 'defined' and node['paper'].startswith(('lem:', 'prop:', 'thm:')):
            numbered[key] = node
    require(len(numbered) == STATUS['paper_results'] == 12, f'Incorrect result set: {list(numbered)}')
    require(META['excluded_manuscript_labels'] == ['prop:restart'] and
            not any(n['paper'] == 'prop:restart' for n in graph['nodes']), 'Changed manuscript scope')
    require(STATUS['external_assumptions'] == EXTERNAL['1.2'] and
            {k: n['requires'] for k, n in numbered.items() if 'requires' in n} == EXTERNAL,
            'Changed external premises')
    require(STATUS['conditional'] == list(EXTERNAL), 'Unexpected conditional target')
    for label, field in [('stated', 'stated_only'), ('proved', 'proved'),
                         ('conditional', 'conditional')]:
        actual = {key for key, value in numbered.items() if value['status'] == label}
        require(actual == set(STATUS[field]), f'Manifest mismatch: {label}')
    require(len(set(STATUS['proved'])) == len(STATUS['proved']), 'Duplicate numbered proof')
    for key in STATUS['proved']:
        require(numbered[key].get('build', 'main') in ('main', 'upstream'),
                f'Unknown build layer for {key}')
    print(f"Graph: {len(seen)} nodes, {len(numbered)} in-scope results, "
          f"{len(STATUS['proved'])} direct and {len(STATUS['conditional'])} conditional registered")
    return graph, numbered


def check_manuscript(graph, numbered, directory):
    for name, expected in META['sha256'].items():
        data = (directory / name).read_bytes()
        require(hashlib.sha256(data).hexdigest() == expected, f'Changed manuscript: {name}')
        text = data.decode('utf-8')
        labels = set(re.findall(r'\\label\{([^}]+)\}', text))
        require(all(n['paper'] in labels for n in graph['nodes']), f'Unknown label: {name}')
        results = re.findall(
            r'\\begin\{(?:theorem|lemma|proposition)\}(?:\[.*?\])?\s*\\label\{([^}]+)\}', text)
        expected_labels = [n['paper'] for n in numbered.values()] + META['excluded_manuscript_labels']
        require(sorted(results) == sorted(expected_labels),
                f'Numbered result mismatch: {name}')
        print(f'Manuscript hash and labels: {name} OK')


def check_sources():
    lock = json.loads((ROOT / 'blueprint/contracts.json').read_text(encoding='utf-8'))
    for name, digest in lock['modules'].items():
        text = (ROOT / name).read_text(encoding='utf-8')
        require(hashlib.sha256(text.encode('utf-8')).hexdigest() == digest,
                f'Statement layer changed: {name}. Review against the frozen contract first.')
    print(f"Statement lock {lock['version']}: {len(lock['modules'])} modules OK")
    # Deliberately conservative: even a marker in a comment calls for review.
    files = [*ROOT.glob('*.lean'), *(ROOT / 'DoubleExp').rglob('*.lean'),
             *(ROOT / 'upstream').glob('*.lean'), *(ROOT / 'upstream/PoolProbe').rglob('*.lean')]
    lines = 0
    for path in files:
        text = path.read_text(encoding='utf-8')
        lines += len(text.splitlines())
        match = PROOF_MARKER.search(text)
        require(not match, f'Proof marker in {path}: {match}')
        require(all(len(line) <= 100 for line in text.splitlines()), f'Long line: {path}')
    print(f'Project Lean source: {len(files)} files, {lines} physical lines; no flagged markers')


def build_and_audit(root, expected):
    subprocess.run(['lake', 'build'], cwd=root, check=True)
    run = subprocess.run(['lake', 'env', 'lean', 'Audit.lean'], cwd=root,
                         stdout=subprocess.PIPE, encoding='utf-8')
    print(run.stdout, end='')
    run.check_returncode()
    names = set()
    for name, raw in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", run.stdout):
        extra = {s.strip() for s in raw.split(',') if s.strip()} - set(STATUS['permitted_axioms'])
        require(not extra, f'Nonstandard axioms: {name}: {extra}')
        names.add(name)
    names.update(re.findall(r"'([^']+)' does not depend on any axioms", run.stdout))
    require(names == expected, f'Unexpected audit coverage: {names ^ expected}')


def check_pool_pressure():
    """Supplement the type and axiom checks with a snapshot-specific import inventory."""
    config = META['pool_pressure']
    manifest = json.loads((ROOT / 'upstream/lake-manifest.json').read_text(encoding='utf-8'))
    pkg = next(p for p in manifest['packages'] if p['name'].strip('«»') == 'lean-pool')
    repo = ROOT / 'upstream' / manifest['packagesDir'] / 'lean-pool'
    head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=repo, text=True).strip()
    require(head == pkg['rev'] == config['rev'], f'Unexpected Lean Pool revision: {head}')
    subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--', 'LeanPool/CaffarelliKohnNirenberg'],
                   cwd=repo, check=True)
    pending, seen = list(config['roots']), set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        require(name.startswith('LeanPool.CaffarelliKohnNirenberg.') and
                not name.endswith(('.Challenge', '.Submission', '.Imports')), name)
        seen.add(name)
        path = Path(*name.split('.'))
        text = (repo / path.with_suffix('.lean')).read_text(encoding='utf-8')
        require(not PROOF_MARKER.search(text), f'Proof marker in {name}')
        require((repo / '.lake/build/lib/lean' / path.with_suffix('.olean')).is_file(),
                f'Missing compiled dependency: {name}')
        code = re.sub(r'/\-.*?\-/', '', text, flags=re.S)
        pending.extend(re.findall(r'^(?:(?:public|meta|all) )*import (LeanPool\.[\w.]+)', code, re.M))
    require(len(seen) == config['modules'], f'Changed pressure inventory: {len(seen)}')
    print(f'Pressure library: {head[:12]}, {len(seen)} CKN modules, no flagged markers')


def check_pool_tauceti():
    """Audit the direct TauCeti roots and their pinned source and build closures."""
    config = META['pool_tauceti']
    manifest = json.loads((ROOT / 'upstream/lake-manifest.json').read_text(encoding='utf-8'))
    pkg = next(p for p in manifest['packages'] if p['name'] == 'TauCeti')
    repo = ROOT / 'upstream' / manifest['packagesDir'] / 'TauCeti'
    head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=repo, text=True).strip()
    require(head == pkg['rev'] == config['rev'], f'Unexpected TauCeti revision: {head}')
    imports = re.compile(r'^(?:(?:public|meta|all) )*import (TauCeti\.[\w.]+)', re.M)
    direct = set()
    for path in [*(ROOT / 'upstream').glob('*.lean'),
                 *(ROOT / 'upstream/PoolProbe').rglob('*.lean')]:
        direct.update(imports.findall(path.read_text(encoding='utf-8')))
    require(direct == set(config['roots']), f'Changed TauCeti imports: {direct}')
    subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--', 'TauCeti'], cwd=repo, check=True)
    # One reviewed prose occurrence in this pinned snapshot. Scan the rest of the file as usual.
    prose = 'Finite real products also admit coordinate-basis estimates and continuous linear equivalences'
    pending, seen = list(direct), set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        path = Path(*name.split('.'))
        text = (repo / path.with_suffix('.lean')).read_text(encoding='utf-8')
        lines = text.splitlines()
        if name == 'TauCeti.Analysis.Normed.Operator.Basic':
            require(lines[100:101] == [prose], f'Changed reviewed TauCeti comment: {name}')
            lines[100] = ''
        require(not PROOF_MARKER.search('\n'.join(lines)), f'Proof marker in {name}')
        require((repo / '.lake/build/lib/lean' / path.with_suffix('.olean')).is_file(),
                f'Missing compiled dependency: {name}')
        pending.extend(imports.findall(re.sub(r'/\-.*?\-/', '', text, flags=re.S)))
    require(len(seen) == config['modules'], f'Changed TauCeti inventory: {len(seen)}')
    print(f'TauCeti: {head[:12]}, {len(seen)} modules, no flagged proof markers; one reviewed prose line')


def unresolved(numbered, *, pool=False):
    """In the Mathlib-only library the joint proofs are not available."""
    return {key for key, n in numbered.items()
            if n['status'] != 'proved' or (not pool and n.get('build') == 'upstream')}


def conditional_checks(graph, numbered, *, pool=False, reductions=False):
    """Reconstruct the exact chain of arrows, separately from unconditional proofs."""
    namespace = graph['namespace'] + '.'
    types = {key: namespace + node['lean'] for key, node in numbered.items()}
    # Retain the eleven prior reductions, separately from the final conditional result.
    open_keys = unresolved(numbered, pool=pool and not reductions)
    open_types = {types[key] for key in open_keys}
    seen = set()
    checks = []
    proofs = META['pool_audit' if pool else 'auxiliary_proofs']
    field = 'pool_conditional_results' if pool else 'conditional_results'
    if reductions:
        field = 'pool_reductions'
        require(pool and len(META[field]) == 11, 'Lost a joint reduction check')
    elif pool:
        require([item['target'] for item in META[field]] == STATUS['conditional'],
                'Missing or duplicate conditional result')
    for item in META[field]:
        key, proof, inputs = item['target'], item['proof'], item['requires']
        require(key in open_keys, f'Not an open conditional target in this layer: {key}')
        require(proof in proofs and proof not in seen,
                f'Unaudited or duplicate conditional proof: {proof}')
        require(inputs and len(set(inputs)) == len(inputs) and types[key] not in inputs,
                f'Empty, duplicate or self-dependent inputs: {proof}')
        require(set(inputs) <= open_types.union(EXTERNAL.get(key, [])),
                f'Unknown or already proved inputs: {proof}')
        if pool and not reductions:
            require(inputs == EXTERNAL[key], f'Changed final premises: {proof}')
        seen.add(proof)
        signature = ' → '.join([*inputs, types[key]])
        checks.append(f'example : {signature} := {proof}')
    return checks


def analytic_checks(graph, numbered):
    """Keep non-numbered analytic obligations separate from numbered-only inputs."""
    elliptic = ['DoubleExp.LocalSmallness', 'DoubleExp.Elliptic.Interior',
                'DoubleExp.Elliptic.ScalarEstimate (3 / 2)']
    allowed = {
        ('2.1', 'DoubleExp.Smallness.of_center'): ['DoubleExp.Smallness.CenterEstimate'],
        ('3.1', 'DoubleExp.stopping_of_pressure'):
            ['DoubleExp.LocalSmallness', 'DoubleExp.PressureBound (3 / 2)'],
        ('3.2', 'DoubleExp.concentration_of_test'): ['DoubleExp.Backward.UnitTest'],
        ('3.1', 'DoubleExp.stopping_of_elliptic'): elliptic,
        ('3.2', 'DoubleExp.concentration_of_elliptic'): elliptic,
        ('3.3', 'DoubleExp.epoch_of_pressure'):
            ['DoubleExp.LocalSmallness', 'DoubleExp.PressureBound (9 / 4)'],
    }
    checks = []
    for item in META['analytic_reductions']:
        key, proof, inputs = item['target'], item['proof'], item['requires']
        require(key in unresolved(numbered) and (key, proof) in allowed,
                f'Not an open analytic reduction: {key}')
        require(proof in META['auxiliary_proofs'], f'Unaudited analytic proof: {proof}')
        require(inputs == allowed.pop((key, proof)), f'Unexpected analytic inputs: {proof}')
        target = graph['namespace'] + '.' + numbered[key]['lean']
        signature = ' → '.join([*inputs, target])
        checks.append(f'example : {signature} := {proof}')
    require(not allowed, f'Missing analytic reduction: {list(allowed)}')
    return checks


def main():
    # Redirected Windows consoles otherwise use a legacy code page for Lean names like Q₀.
    sys.stdout.reconfigure(encoding='utf-8')
    sys.stderr.reconfigure(encoding='utf-8')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--paper-dir', type=Path, metavar='DIR',
                        help='also check separately supplied manuscript sources (not bundled)')
    parser.add_argument('--pool', action='store_true',
                        help='include the joint build, Theorem 1.1 and the conditional Theorem 1.2')
    args = parser.parse_args()
    graph, numbered = check_graph()
    if args.paper_dir is not None:
        check_manuscript(graph, numbered, args.paper_dir)
    check_sources()
    targets = {graph['namespace'] + '.' + n['lean'] for n in numbered.values()}
    require(len(targets) == STATUS['paper_results'], 'Missing or duplicate Lean target name')
    require({n['status'] for n in numbered.values()} <= {'stated', 'proved', 'conditional'},
            'A numbered result lost its statement')
    main_proved = [k for k in STATUS['proved'] if numbered[k].get('build', 'main') == 'main']
    joint_proved = [k for k in STATUS['proved'] if numbered[k].get('build') == 'upstream']
    namespace = graph['namespace'] + '.'
    proof_names = {key: namespace + numbered[key]['proof'] for key in STATUS['proved']}
    require(len(set(proof_names.values())) == len(proof_names), 'Duplicate proof name')
    require(not targets.intersection(proof_names.values()), 'A statement was used as a proof')
    targets.update(proof_names[key] for key in main_proved)
    for key in joint_proved:
        require(proof_names[key] in META['pool_audit'], f'Unaudited joint proof: {key}')
    implications = conditional_checks(graph, numbered)
    analytic = analytic_checks(graph, numbered)
    build_and_audit(ROOT, targets | set(META['auxiliary_proofs']))
    if main_proved or implications or analytic:
        checks = ['import DoubleExp', 'open DoubleExp'] + [
            f"example : {numbered[k]['lean']} := {numbered[k]['proof']}" for k in main_proved]
        checks.extend(implications)
        checks.extend(analytic)
        subprocess.run(['lake', 'env', 'lean', '--stdin'], cwd=ROOT,
                       input='\n'.join(checks) + '\n', encoding='utf-8', check=True)
        print(f'Checked {len(implications)} conditional signatures separately from numbered proofs.')
        print(f'Checked {len(analytic)} analytic reductions in the Mathlib-only build.')
    verified = len(main_proved)
    conditional = 0
    if args.pool:
        build_and_audit(ROOT / 'upstream', set(META['pool_audit']))
        check_pool_pressure()
        check_pool_tauceti()
        reductions = conditional_checks(graph, numbered, pool=True, reductions=True)
        implications = conditional_checks(graph, numbered, pool=True)
        # Generate direct, argument-free assignments independently of Audit.lean.
        direct = [f"example : {namespace}{numbered[k]['lean']} := {proof_names[k]}"
                  for k in joint_proved]
        checks = reductions + implications + direct
        subprocess.run(['lake', 'env', 'lean', '--stdin'], cwd=ROOT / 'upstream',
                       input='import PoolProbe\n' + '\n'.join(checks) + '\n',
                       encoding='utf-8', check=True)
        verified += len(direct)
        conditional = len(implications)
        print(f'Checked {len(reductions)} joint reductions and {len(direct)} direct joint proofs.')
        for item in META['pool_conditional_results']:
            print(f"Conditional {item['target']}: {' → '.join(item['requires'])} → "
                  f"{namespace}{numbered[item['target']]['lean']}")
    print(f'Milestone checks passed: {verified}/{len(numbered)} direct numbered proofs; '
          f'{conditional} final conditional derivation(s) checked separately.')


if __name__ == '__main__':
    main()
