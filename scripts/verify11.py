"""Independently check the mathematical reading of Theorem 1.1 after both Lake builds."""

from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
LEAN = ['lake', 'env', 'lean', '-DautoImplicit=false', '-DwarningAsError=true']
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def check(directory, source):
    proc = subprocess.run([*LEAN, '--stdin'], cwd=directory, input=source, encoding='utf-8',
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(proc.stdout, end='')
    proc.check_returncode()
    expected = set(re.findall(r'^#print axioms ([\w.]+)$', source, re.M))
    seen = set(re.findall(r"'([^']+)' does not depend on any axioms", proc.stdout))
    for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", proc.stdout):
        extra = {a.strip() for a in axioms.split(',')} - ALLOWED
        if extra:
            raise SystemExit(f'Unexpected axioms of {name}: {extra}')
        seen.add(name)
    if not expected or expected != seen:
        raise SystemExit(f'Incomplete axiom audit: {expected ^ seen}')


def main():
    sys.stdout.reconfigure(encoding='utf-8')
    source = (ROOT / 'upstream/Verify11.lean').read_text(encoding='utf-8')
    # The first invocation cannot use the result being checked. Only the import header
    # changes; every definition and comparison proof is identical in both invocations.
    comparison, marker, _ = source.partition('theorem verified : statement')
    first = 'import PoolProbe.Regularity\n'
    if not marker or not comparison.startswith(first):
        raise SystemExit('Unexpected layout of Verify11.lean')
    isolated = ('import DoubleExp.Analysis.Slices\nimport DoubleExp.Growth.Overlap\n'
                'import DoubleExp.Targets\n' + comparison.removeprefix(first) +
                '\n#check Verify11.exact_statement\n#print axioms Verify11.exact_statement\n'
                'end Verify11\n')
    if 'import PoolProbe' in isolated:
        raise SystemExit('The statement comparison must not import the joint proof')
    print('1. Statement equivalence, without the joint proof:')
    check(ROOT, isolated)
    print('2. Direct proof, independent formulation and convention checks:')
    check(ROOT / 'upstream', source)


if __name__ == '__main__':
    main()
