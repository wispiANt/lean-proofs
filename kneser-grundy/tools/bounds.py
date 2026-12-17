"""Print Lean interval certificates for the Kneser finite strip.

Run on 4 10, 11 30 and 31 63 to regenerate BoundsSmall, Medium and High.
The kernel checks every interval with decide +kernel. The search heuristics
and Python integer arithmetic play no part in the Lean proof.
"""

from math import comb as C
from sys import argv
from textwrap import fill


def budget(n, r):
    u = min(r, n - 2*r - 2)
    return (C(2*r, r) + C(n-u-1, r-u)) // 2


def bound(n, m, r, k):
    """Histogram at the upper endpoint, weights at the lower endpoint."""
    N = m - 1
    a = [0] * (N + 1)
    i = 1
    for remaining in range(r - 1, 0, -1):
        while k > C(N - i, remaining):
            for j in range(i + remaining, min(2*r, N + 1)):
                a[j] += C(j - i - 1, remaining - 1)
            k -= C(N - i, remaining)
            i += 1
        i += 1
    for j in range(i, i + k):
        a[j] += 1
    return sum(a[i] * a[j] * C(n-1-i-j, n-3*r)
               for i in range(r, 2*r) for j in range(r, 3*r - i))


def cum(N, r, k, h):
    """Number in the prefix with maximum at most h."""
    if k == 0 or h < r:
        return 0
    if r == 0:
        return 1
    d = C(N-1, r-1)
    if k <= d:
        return cum(N-1, r-1, k, h-1)
    return C(h-1, r-1) + cum(N-1, r, k-d, h-1)


def rect(n, m, r, k):
    """Try rectangles whose side lengths differ by at most one."""
    return max((cum(m-1, r, k, r+i) * cum(m-1, r, k, r+j)
                * C(n-1-2*r-i-j, n-3*r) // 2, i, j)
               for i in range((r+1)//2) for j in range(i, min(i+2, r-i)))


def trial(n, m, r, big):
    limit = budget(n, r)
    a = 2
    bs = []
    while a <= limit:
        if big:
            b, i, j = rect(n, m, r, a)
            bs.append((min(b, limit), i, j))
        else:
            b = bound(n, m, r, a) // 2
            bs.append(min(b, limit))
        if b < a:
            return []
        a = b + 1
    return bs


def intervals(r):
    """The omitted initial points go to rank or exceptional cuts in BoundsGrid."""
    n = {4: 14, 5: 17, 6: 20, 7: 22, 8: 25, 9: 28}.get(r, 3*r)
    big = r >= 31
    while n <= 4*r+1:
        m = min(4*r+1, n+r//5) if big else 4*r+1
        while not (bs := trial(n, m, r, big)):
            if m == n:
                raise ValueError((r, n))
            m = n+(m-n)//2 if big else m-1
        yield n, m, bs
        n = m+1


def generate(a, b):
    if not (4 <= a <= b <= 63):
        raise ValueError((a, b))
    print(f"""module

public import KneserGrundy.Bounds{"Rect" if b >= 31 else ""}

public section

namespace KneserGrundy.Finite
""")
    for r in range(a, b+1):
        row = list(intervals(r))
        proof = "rectInterval" if r >= 31 else "interval"
        for n, m, bs in row:
            u = min(r, n-2*r-2)
            data = fill(str(bs), width=96, initial_indent="      ", subsequent_indent="       ")
            print(f"""theorem balanced_{r}_{n} {{n : Nat}} (hl : {n} ≤ n) (hm : n ≤ {m}) :
    Balanced n {r} :=
  {proof} (u := {u}) (hi := {budget(n, r)}) (bs :=
{data})
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm
""")
        print(f"""theorem balanced_row_{r} {{n : Nat}} (hl : {row[0][0]} ≤ n) (hm : n ≤ {4*r+1}) :
    Balanced n {r} := by""")
        for n, m, _ in row[:-1]:
            print(f'  by_cases h{m} : n ≤ {m}\n  · exact balanced_{r}_{n} (by omega) h{m}')
        print(f'  exact balanced_{r}_{row[-1][0]} (by omega) hm\n')
    print("end KneserGrundy.Finite")


if __name__ == '__main__':
    generate(*map(int, argv[1:]))
