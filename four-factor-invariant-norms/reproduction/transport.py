"""Hints for trace invariance. Lean verifies every chosen transformation."""
from functools import lru_cache
from itertools import permutations
from math import gcd


@lru_cache(None)
def actions(n):
    if n == 4:
        return [(0, *p) for p in permutations((1, 2, 3))]
    return [tuple(a * i % n for i in range(n)) for a in range(n) if gcd(a, n) == 1]


def transport(n, w):
    return _transport(n, tuple(w))


@lru_cache(None)
def _transport(n, w):
    assert len(w) <= 4
    if not w:
        return 0, ()
    steps = 0
    t = w
    for k in range(1, 2*len(w)+1):
        if len(t) >= 2 and t[0]//4 == t[1]//4 and {t[0]%4, t[1]%4} == {0, 1}:
            t = (max(t[:2]),) + t[2:]
            steps = k
            w = t
        else:
            t = t[1:] + t[:1]
    best = None
    for j in range(len(w)):
        u = w[j:] + w[:j]
        for rev in range(2):
            v = u[::-1] if rev else u
            for b, act in enumerate(actions(n)):
                start = act[v[0]//4]
                if n == 4:
                    p = tuple((act[x//4] ^ start)*4 + x%4 for x in v)
                else:
                    p = tuple(((act[x//4] - start) % n)*4 + x%4 for x in v)
                item = p, (steps+j)*16 + rev*8 + b
                if best is None or item < best:
                    best = item
    return best[1], best[0]
