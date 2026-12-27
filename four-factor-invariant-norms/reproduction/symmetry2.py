"""Executable companion to Symmetry2.lean. No assumptions on hints in Lean."""
from collections import Counter
from transport import actions


def transform(n, k, p):
    a = actions(n)[k // 8]
    def move(i):
        return (a[i] ^ (k % 8)) if n == 4 else (a[i] + k % 8) % n
    return [(c, [4*move(x//4)+x%4 for x in w]) for c,w in p]


def tidy(p):
    out = Counter()
    for c,w in p:
        out[tuple(w)] += c
    return [(out[w],list(w)) for w in sorted(out) if out[w]]


def reduction(n, ii, m, r, b, raw, rowlens=None):
    assert m == r == [[1,[]]]
    tau = 1 if n == 4 else 8*(len(actions(n))-1)+1
    gs = {4:[0,24,32],5:[0,8,16,24],6:[0],7:[0,8,16,24,32,40]}[n]
    right = [tidy([t for k in gs for t in transform(n,k,x)]) for x in b]
    out = []
    for i,p in enumerate(b):
        global_ = i >= 13 and n != 6
        def keep(w):
            ids = [x//4 for x in w]
            if global_:
                return ids in ([0,2],[2,0])
            return 0 in ids and (1 not in ids or ids[0] == 0)
        u = [(c,w[::-1]) for c,w in p if keep(w)]
        v = [t for k in (gs if global_ else [0]) for t in transform(n,k,u)]
        assert tidy(v+[(-c,w) for c,w in transform(n,tau,v)]) == tidy((c,w[::-1]) for c,w in p)
        assert tidy(transform(n,tau,p)) == tidy((-c,w) for c,w in p)
        y = right if global_ else b
        out.extend((2*c*d*raw[j-i]*(1 if i==j else 2),w+z)
                   for c,w in u for j in range(i,len(b)) for d,z in y[j])
        raw = raw[len(b)-i:]
        if rowlens is not None:
            rowlens.append(len(out))
    return out
