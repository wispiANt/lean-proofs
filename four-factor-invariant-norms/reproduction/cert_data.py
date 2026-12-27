"""Regenerate Lean data using the basis lists written by bases.py."""
import itertools
import math
import json
from pathlib import Path
import textwrap

BASE = Path(__file__).resolve().parent


def auto(n):
    if n == 4:
        ps = [(0, *p) for p in itertools.permutations([1, 2, 3])]
    else:
        ps = [tuple(a*x % n for x in range(n)) for a in range(n) if math.gcd(n, a) == 1]
    acts = [list(p) for p in ps]
    comp = [[ps.index(tuple(p[j] for j in q)) for q in ps] for p in ps]
    minus = [(n-i) % n for i in range(n)] if n != 4 else [0, 1, 2, 3]
    return f"""def A{n} : Autos {n} {len(ps)} where
  act := fun i j => Autos.index {n} (({acts} : List (List ℕ))[i.val]!.getD j.val 0)
  comp := fun i j => Autos.index {len(ps)} (({comp} : List (List ℕ))[i.val]!.getD j.val 0)
  minus := fun i => Autos.index {n} (({minus} : List ℕ).getD i.val 0)

theorem valid{n} : A{n}.Valid := by constructor <;> decide +kernel
"""


def pack(items, base):
    assert all(0 <= a < base for a in items)
    return (len(items), sum(a*base**i for i, a in enumerate(items)))


def encode(t):
    c, w = t
    if not w:
        key = 0
    elif len(w) == 1:
        key = 1+w[0]
    else:
        assert len(w) == 2
        key = 33+w[0]*32+w[1]
    return (c+2)*1225+key


def factor(p):
    if p == [[1, []]]:
        return '.id'
    if len(p) == 1:
        a, w = p[0]
        assert a == 1 and len(w) == 1
        i, j = divmod(w[0], 4)
        return f".{'bhuv'[j]} {i}"
    if len(p) == 2:
        i = p[1][1][0] // 4
        assert p == [[1, []], [-1, [4*i]]]
        return f'.k {i}'
    i = p[0][1][0] // 4
    assert p == [[1 if a < 2 else -1, [4*i+a]] for a in range(4)]
    return f'.w {i}'


def data(n):
    bs = json.loads((BASE.parent / f'.lake/basis-{n}.json').read_text())
    den, raw = json.loads((BASE / f'four-cutoff-{n}.json').read_text())
    result = []
    names = []
    for i, (m, (r, b)) in enumerate(bs):
        name = f'b{n}_{i}'
        names.append(name)
        rows = []
        for j in range(len(b), 0, -1):
            rows.append(raw[:j])
            raw = raw[j:]
        basis = str([pack(list(map(encode, f)), 10000) for f in b])
        grams = str([pack([a+500000000 for a in row], 1000000000) for row in rows])
        result.append(f'def {name} : Block := packed ({factor(m)}) ({factor(r)})\n' +
                      textwrap.fill(basis, width=100, initial_indent='  ', subsequent_indent='  ',
                                    break_long_words=False, break_on_hyphens=False)+'\n'+
                      textwrap.fill(grams, width=100, initial_indent='  ', subsequent_indent='  ',
                                    break_long_words=False, break_on_hyphens=False))
    assert not raw
    result.append(f'def d{n} : ℤ := {den}')
    result.append(f'def bs{n} : List Block :=\n'+textwrap.fill('['+', '.join(names)+']', width=100,
                                                               initial_indent='  ', subsequent_indent='  '))
    return '\n\n'.join(result)+'\n'


def write(name, content):
    file = BASE.parent / 'Four' / f'Cert{name}.lean'
    imports = 'Four.CertPacked' if name.startswith('Data') else 'Four.CertSharp'
    from modules import write_module
    write_module(file, 'import '+imports+'\n\nnamespace UI4.Small.Cert\n\n'
                    'set_option maxRecDepth 100000\nset_option maxHeartbeats 100000000\n\n' +
                    content+'\nend UI4.Small.Cert\n')


if __name__ == '__main__':
    write('Autos', '\n'.join(auto(i) for i in range(4, 8)))
    for n in range(4, 8):
        write(f'Data{n}', data(n))
