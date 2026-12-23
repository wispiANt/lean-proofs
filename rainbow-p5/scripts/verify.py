"""Exact verification of the quartic certificate for Conjecture 36.

Run with Python 3.10 or newer. No third-party libraries or solver required.
"""
from collections import Counter
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path


def require(ok):
    if not ok:
        raise ValueError("certificate check failed")


colors = range(4)
families = range(8)


def accepts(s, c, d):
    # s < 4 is a star center. Otherwise s-4 is the excluded color.
    if s < 4:
        return s in (c, d)
    return s - 4 not in (c, d)


def allowed(v, u, c):
    p, s = v
    q, t = u
    return (c in p and c in q and
            all(accepts(s, c, d) for d in q if d != c) and
            all(accepts(t, c, d) for d in p if d != c))


def types():
    raw = [(frozenset(i for i in colors if mask & (1 << i)), s)
           for mask in range(1, 16) for s in families]
    # Each column contributes four bits to each row.
    row = [sum(1 << (4 * j + c) for j, u in enumerate(raw)
               for c in colors if allowed(v, u, c)) for v in raw]
    keep = list(range(len(raw)))
    mask = (1 << (4 * len(raw))) - 1
    while True:
        victim = next((i for i in keep if any(
            i != j and row[i] & mask & ~row[j] == 0 for j in keep)), None)
        if victim is None:
            break
        keep.remove(victim)
        mask ^= 15 << (4 * victim)
    result = [raw[i] for i in keep]
    require(len(result) == 64)
    return result


def change_colors(v, perm):
    p, s = v
    return frozenset(perm[i] for i in p), (s // 4) * 4 + perm[s % 4]


def check_types(V):
    # Also check the three incidence facts used in the analytic estimate.
    core = [V.index((frozenset({0, i}), 0)) for i in (1, 2, 3)]
    B = V.index((frozenset({1, 2, 3}), 4))
    for j, (p, _) in enumerate(V):
        if 0 in p:
            require(not any(allowed(V[j], V[B], c) for c in colors))
            if len(p) == 2 and j not in core:
                require(any(not allowed(V[j], V[k], 0) for k in core))
        elif j != B:
            require(any(not allowed(V[j], V[B], c) for c in (1, 2, 3)))
        for i, k in enumerate(core, 1):
            if allowed(V[k], V[j], i):
                require(p in ({i}, {0, i}))
    return set(core + [B])


def polynomial(V, core):
    n = len(V)
    factors = {
        "D": [((i, j), 264935 - 1000000 * allowed(V[i], V[j], 0))
              for i, j in product(range(n), repeat=2)],
        "P": [((j,), 514718 - 1000000 * (0 in p))
              for j, (p, _) in enumerate(V)],
        "Q": [((j,), 1000000 * (j in core) - 948530) for j in range(n)]
    }
    raw = Counter()
    kinds = Counter()
    for line in Path(__file__).with_name("certificate.txt").read_text().splitlines():
        kind, *ids, weight = line.split()
        w = int(weight)
        ids = tuple(map(int, ids))
        require(kind in factors and w > 0)
        require(len(ids) == (2 if kind == 'D' else 3) and
                all(i in range(n) for i in ids))
        kinds[kind] += 1
        for suffix, factor in factors[kind]:
            raw[tuple(sorted(ids + suffix))] += w * factor
    print("Weights", dict(kinds))
    return raw


def verify():
    V = types()
    core = check_types(V)
    print("Types", len(V), "core", sorted(core))
    raw = polynomial(V, core)
    perms = [[V.index(change_colors(v, p)) for v in V]
             for p in permutations(colors)]
    checked = set()
    totals = []
    for a, b, c, d in combinations_with_replacement(range(len(V)), 4):
        if (a, b, c, d) in checked:
            continue
        orbit = {tuple(sorted((p[a], p[b], p[c], p[d]))) for p in perms}
        total = sum(raw[m] for m in orbit)
        require(total > 0)
        totals.append(total)
        checked.update(orbit)
    print("Monomials", len(checked), "orbits", len(totals),
          "minimum orbit sum", min(totals))


if __name__ == "__main__":
    verify()
