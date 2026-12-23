"""Construct nonnegative ordered multipliers."""
import sys
from pathlib import Path
from collections import Counter
from itertools import permutations

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent))
from verify import types, allowed, change_colors, check_types

V = types()
core = check_types(V)
perms = [[V.index(change_colors(v,p)) for v in V] for p in permutations(range(4))]
weights = {k: Counter() for k in 'DPQ'}
for line in (here.parent/'certificate.txt').read_text().splitlines():
    kind,*indices,w = line.split()
    ids = tuple(map(int,indices))
    # Sum over S3 fixing color zero. Convert unordered to ordered weights:
    # 4 for each ordered D coefficient, 6 for each ordered P or Q coefficient.
    for p in perms[:6]:
        for key in permutations(p[i] for i in ids):
            weights[kind][key] += int(w) * (2 if kind == 'D' else 1)

def pack(vals, width):
    out = 0
    for i,v in enumerate(vals):
        assert 0 <= v < (1<<width)
        out |= v << (width*i)
    return hex(out)

def tree(rows, start=0):
    if len(rows)==1: return rows[0]
    half=len(rows)//2
    return f'(if a < {start+half} then {tree(rows[:half],start)} else {tree(rows[half:],start+half)})'

def write_tables(out):
    print('import Std\nnamespace RainbowP5\nset_option maxRecDepth 8192',file=out)
    def emit(name,x): print(f'def {name} : Nat := {x}',file=out)
    N = range(64)
    emit('pal', pack((int(0 in v[0]) for v in V),1))
    emit('core', pack((int(i in core) for i in N),1))
    emit('adj', pack((int(allowed(u,v,0)) for u in V for v in V),1))
    # Transform input indices by the four inverse coset representatives.
    for c in range(4):
        p = perms[6*c]
        emit(f'swap{c}',pack((p.index(i) for i in N),6))
    for k,cnt in weights.items():
        width = 64 if k=='D' else 4096
        rows = [[0]*width for _ in N]
        for (a,*rest),w in cnt.items():
            rows[a][rest[0]*64+rest[1] if len(rest)==2 else rest[0]] = w
        names=[]
        for i,row in enumerate(rows):
            name=f'row{k}{i}'
            emit(name,pack(row,24))
            names.append(name)
        print(f'def tab{k} (a : Nat) : Nat := {tree(names)}',file=out)
    print('end RainbowP5',file=out)
