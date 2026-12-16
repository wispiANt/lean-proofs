"""Exact trace certificates for the four-factor cutoff (see informal-proof.md), n = 4,5,6,7.

All arithmetic is integral, except the rational nullspace calculation.
Use Python 3.10+ and SymPy.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from json import loads
from math import gcd
from pathlib import Path

from sympy import Matrix


def scale(k, poly):
    return [(k*a, w) for a, w in poly]


def mul(*polys):
    out = [(1, ())]
    for poly in polys:
        out = [(a*b, v+w) for a, v in out for b, w in poly]
    return out


def star(poly):
    return [(a, w[::-1]) for a, w in poly]


def kernel(rows, forms):
    if not rows:
        return forms
    vectors = Matrix(rows).nullspace()
    assert all(int(x) == x for v in vectors for x in v)
    return [sum((scale(int(a), f) for a, f in zip(v, forms) if a), [])
            for v in vectors]


def positive_matrix(d, data):
    M = [[0]*d for _ in range(d)]
    for i, j in combinations_with_replacement(range(d), 2):
        M[i][j] = M[j][i] = next(data)
    # Bareiss updates of symmetric trailing blocks. Pivots are leading minors.
    def exact_quotient(x, y):
        q, r = divmod(x, y)
        assert r == 0
        return q

    A, prev = M, 1
    while A:
        pivot = A[0][0]
        assert pivot > 0
        A = [[exact_quotient(pivot*x - row[0]*y, prev) for x, y in zip(row[1:], A[0][1:])]
             for row in A[1:]]
        prev = pivot
    return M


def check(n, entry):
    denom, raw = entry
    assert denom > 0 and all(type(x) is int for x in [denom] + raw)
    data = iter(raw)
    labels = range(n)
    if n == 4:
        # Translation by XOR and all linear automorphisms of the Klein group.
        orbit = list(permutations(labels))
    else:
        orbit = [tuple((a*i+b) % n for i in labels)
                 for a, b in product(labels, repeat=2) if gcd(a, n) == 1]

    @lru_cache(None)
    def canonical(word):
        if not word:
            return ()
        for j, (i, a) in enumerate(word):
            h, b = word[j-1]
            if i == h and {a, b} == {"B", "H"}:
                k = j if a == "B" else (j-1) % len(word)
                return canonical(word[:k]+word[k+1:])
        best = word
        for p in orbit:
            v = tuple((p[i], a) for i, a in word)
            for j, (i, _) in enumerate(v):
                if i == 0:
                    r = v[j:]+v[:j]
                    best = min(best, r, r[:1]+r[:0:-1])
        return best

    residual = Counter()

    def add(factor, poly):
        for a, word in poly:
            residual[canonical(word)] += factor*a

    I = [(1, ())]
    letters = list(product(labels, "BHUV"))
    symbols = {x: [(1, (x,))] for x in letters}
    for i in labels:
        symbols[i, "X"] = symbols[i, "B"] + symbols[i, "H"]
        symbols[i, "D"] = symbols[i, "U"] + symbols[i, "V"]
        symbols[i, "K"] = I + scale(-1, symbols[i, "B"])
        symbols[i, "W"] = symbols[i, "X"] + scale(-1, symbols[i, "D"])

    def gram(M, N, basis):
        G = positive_matrix(len(basis), data)
        # Off-diagonal entries coincide after reversal and cyclic rotation.
        for i, j in combinations_with_replacement(range(len(basis)), 2):
            if G[i][j]:
                add(-20*G[i][j]*(1+(i != j)), mul(M, star(basis[i]), N, basis[j]))

    # The target multiplied by 20(n-1)(n-2)(n-3), at position zero.
    L = (n-1)*(n-2)*(n-3)
    for factor, word in [(20, "DXXX"), (20, "WHHH"), (78, "DK"), (-46, "DKK"),
                         (16, "DKKK"), (60, "WH"), (55, "WHH"), (8, "DW")]:
        add(denom*L*factor, mul(*(symbols[0, a] for a in word)))
    for a, b, d in product(labels, repeat=3):
        if n == 4:
            w = [a, a ^ b, b ^ d, d]
            pairs = sum(a == j for j in w[1:])
        else:
            w = [a, (b-a) % n, (d-b) % n, (-d) % n]
            pairs = sum((a+j) % n == 0 for j in w[1:])
        r = w.count(0)
        c = n**3*(r == 4) - n**2*(r*(r-1)//2) + n*pairs + 2*n*r - 6
        add(-20*denom*c, mul(symbols[0, "U"] + scale(-1, symbols[0, "V"]),
                            symbols[a, "X"], symbols[b, "X"], symbols[d, "X"]))

    # Two positive localizers around linear forms.
    def value(letter, i, t):
        j, a = letter
        return dict(B=int(j == i), H=(t-1)*(j == i), U=t*(j == i), V=0,
                    W=0, K=int(j != i), I=1)[a]

    seen = set()
    coords = letters + [(-1, "I")]
    for M, N in combinations_with_replacement(product(labels, "BHUVWK"), 2):
        key = min(tuple(sorted((p[i], a) for i, a in (M, N))) for p in orbit)
        if key in seen:
            continue
        seen.add(key)
        rows = [[value(x, i, t) for x in coords]
                for i, t in product(labels, (2, 3)) if value(M, i, t)*value(N, i, t)]
        if M[1] in "BKW" and N[1] in "BKW":
            rows += [[int(j == k) for j in range(len(coords))]
                     for k, (_, a) in enumerate(coords) if a in "IB"]
        for i, a in (M, N):
            if a in "KH":
                rows.append([int(x == (i, "H" if a == "K" else "B")) for x in coords])
        basis = kernel(rows, [symbols[x] for x in letters]+[I])
        if M == N and M[1] == "V":
            assert I in basis
        if M[0] != N[0] and {M[1], N[1]} in ({"U", "B"}, {"U", "H"}):
            assert I in basis
        gram(symbols[M], symbols[N], basis)

    # Ordinary squares of polynomials of degree at most two.
    types = list("HUV") + [a+b for a, b in product("BHUV", repeat=2)
                           if a+b not in ("BB", "BH", "HB")]
    evals = []
    for t in (2, 3, 4):
        row = []
        for word in types:
            val = 1
            for a in word:
                val *= value((0, a), 0, t)
            row.append(val)
        evals.append(row)
    u, v = [1, -1, 0, 0]+[0]*(n-4), [0, 0, 1, -1]+[0]*(n-4)
    for kind in range(4):
        basis = []
        if kind < 2:
            coeff = [1]*n if kind == 0 else u
            forms = [[(c, tuple((i, a) for a in word)) for i, c in enumerate(coeff) if c]
                     for word in types]
            basis.extend(kernel(evals, forms))
        for sign in ([1, -1] if kind == 1 else [1]):
            for a, b in product("BHUV", repeat=2):
                if a == b == "B":
                    continue
                form = []
                for i, j in permutations(labels, 2):
                    t = [1, u[i]+sign*u[j], u[i]*v[j]+v[i]*u[j],
                         u[i]*v[j]-v[i]*u[j]][kind]
                    if t:
                        form.append((t, ((i, a), (j, b))))
                basis.append(form)
        gram(I, I, basis)

    # Additional cyclic sums at n=6.
    extra = 0
    if n == 6:
        for r in ([1]*6, [1, -1]*3, [2, -1, -1]*2, [2, 1, -1, -2, -1, 1]):
            basis = []
            for h, a, b in product((1, 2, 3), "BHUV", "BHUV"):
                if a == b == "B":
                    continue
                basis.append([(t, ((i, a), ((i+h) % 6, b))) for i, t in enumerate(r)])
            gram(I, I, basis)
            extra += 1

    assert next(data, None) is None
    assert all(x == 0 for x in residual.values())
    print(f"n={n} verified ({len(seen)+4+extra} positive definite blocks)")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for n in range(4, 8):
        check(n, loads(Path(__file__).with_name(f"four-cutoff-{n}.json").read_text()))
