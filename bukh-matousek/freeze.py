#!/usr/bin/env python3
"""Check or write the standalone challenge from the proof's frozen source.

Run inside the Lean project with Python 3. The proof imports BM.Statement,
which contains the specification and the executable definitions. Keep it
byte-identical in Challenge, including the module header. Only replace the
final theorem proof from Solution with a hole.
"""
import argparse
import difflib
from pathlib import Path
import re
import sys


def challenge() -> str:
    body = Path('BM/Statement.lean').read_text(encoding='utf-8')
    solution = Path('Solution.lean').read_text(encoding='utf-8')
    _, marker, declaration = solution.partition('namespace BM.Rational\n')
    header, sep, proof = declaration.partition(' :=\n')
    if (not marker or not sep or header.count('theorem decidability ') != 1
            or not proof.endswith('\nend BM.Rational\n')):
        raise SystemExit('Unexpected Solution.lean structure. Review the theorem header.')
    text = body.rstrip() + '\n\n' + marker + header + ' := by sorry\n\nend BM.Rational\n'
    if re.findall(r'^(?:public )?import .*$', text, re.M) != ['public import Std']:
        raise SystemExit('Unexpected import in statement.')
    if re.findall(r'\b(?:sorry|admit|axiom|partial|opaque|noncomputable)\b', text) != ['sorry']:
        raise SystemExit('Unexpected hole or unreviewed declaration in statement.')
    if len(text.encode('utf-8')) > 100 * 1024 or len(text.splitlines()) > 1000:
        raise SystemExit('Statement exceeds submission limits.')
    return text


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='regenerate Challenge.lean')
    options = parser.parse_args()
    expected = challenge()
    target = Path('Challenge.lean')
    if options.write:
        target.write_bytes(expected.encode('utf-8'))
    elif target.read_bytes() != expected.encode('utf-8'):
        sys.stderr.writelines(difflib.unified_diff(
            target.read_bytes().decode('utf-8').splitlines(keepends=True),
            expected.splitlines(keepends=True), fromfile=str(target), tofile='generated'))
        raise SystemExit('Challenge drifted. Review changes before regenerating with --write.')
