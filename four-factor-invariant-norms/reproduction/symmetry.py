"""Compress invariant rows using generators of the affine symmetry group."""
from collections import Counter
from functools import lru_cache
from transport import actions


def generators(n):
    return {4: [1, 8, 16], 5: [1, 8], 6: [1, 8], 7: [1, 16]}[n]


def apply(n, a, w):
    p, j = actions(n)[a//8], a%8
    return tuple(4*((p[x//4]^j) if n == 4 else (p[x//4]+j)%n) + x%4 for x in w)


@lru_cache(None)
def path(n, w):
    orbit = {w: ()}
    queue = [w]
    for u in queue:
        for i, a in enumerate(generators(n)):
            v = apply(n, a, u)
            if v not in orbit:
                orbit[v] = (*orbit[u], i)
                queue.append(v)
    v = min(orbit)
    h = orbit[v]
    assert len(h) <= 8
    return v, sum(k << (2*i) for i, k in enumerate((*h, 3)[:8]))


def hints(n, b):
    return [sum(path(n, tuple(w[::-1]))[1] << (16*i) for i, (_, w) in enumerate(p)) for p in b]


def reduction(n, ii, m, r, b, raw, rowlens=None):
    assert m == r == [[1, []]]
    out = []
    for j, p in enumerate(b):
        left = Counter()
        for c, w in p:
            left[path(n,tuple(w[::-1]))[0]] += c
        for u, c in sorted(left.items()):
            if c:
                for k, q in enumerate(b[j:]):
                    out.extend((c*raw[k]*(2 if k else 1)*a, u+tuple(w)) for a,w in q)
        raw = raw[len(b)-j:]
        if rowlens is not None:
            rowlens.append(len(out))
    return out


def weights(ii):
    return [[1,1,1,1,1,1], [1,-1,1,-1,1,-1],
            [2,-1,-1,2,-1,-1], [2,1,-1,-2,-1,1]][ii-88]


def reduction3(n, ii, m, r, b, raw, rowlens=None):
    assert n == 6 and 88 <= ii <= 91 and m == r == [[1, []]]
    out = []
    for j, p in enumerate(b):
        u = tuple(p[0][1][::-1])
        for k, q in enumerate(b[j:]):
            out.extend((6*raw[k]*(2 if k else 1)*a, u+tuple(w)) for a,w in q)
        raw = raw[len(b)-j:]
        if rowlens is not None:
            rowlens.append(len(out))
    return out
