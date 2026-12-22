"""Compare the proved maximum with the Koch-Narayan bound m(n, g) (arXiv:2511.01719v1, Conjecture 1).

M(n, g) is allFormula / KN.sharp_maximum. m is the paper's formula, summed literally, with the printed
Phi and with the Phi the construction of Theorem 4 needs. Section 9 of informal-proof.md proves the
comparison for all g >= 2, n >= 3g; this script is an independent numerical check of the same claims.
Usage: python3 compare_m.py [gmax] [tmax]   (default 39 300; a few seconds)
"""
import sys


def M(n, g):
    t = n - 3 * g
    return n - g + 2 * (g - 1) * (t + 1) + max(2 * g - 4 - t, 0) ** 2 // 8 + max(t - 2 * g + 3, 0) ** 2 // 4


def m(n, g, printed):
    c, f, t = (g + 1) // 2, g // 2, n - 3 * g
    phi = max(0, t - 2 * c - f + 1) if printed else max(0, t - 2 * c + f - 1)
    return (2 * g + 2 * c * f + min(t, 2 * c - f + 1) * (2 * c + 1)
            + sum(2 * c + 1 + (i + 1) // 2 for i in range(1, phi + 1)))


def kochNarayan(a, t):  # Perfect.Stars.kochNarayan
    return 4 * a + 2 * a * a + (a + 1) * (2 * a + 1) + 2 * t * (2 * a + 1) + t * (t + 1)


gmax, tmax = (int(x) for x in sys.argv[1:3]) if len(sys.argv) > 2 else (39, 300)
bad = 0
for g in range(2, gmax + 1):
    for t in range(tmax + 1):
        n = 3 * g + t
        big, mi, mp = M(n, g), m(n, g, False), m(n, g, True)
        equal = g <= 3 or t == 0
        bad += (big == mi) != equal or big < mi or mp > mi or (g <= 3 and mp != mi)
for a in range(2, gmax // 2 + 1):
    for t in range(1, tmax // 2):
        bad += kochNarayan(a, t) != m(7 * a + 1 + 2 * t, 2 * a, False)
print(f"g <= {gmax}, n - 3g <= {tmax}: M = m exactly for g = 2, 3 and n = 3g; M > m otherwise;"
      f" printed m <= intended m; kochNarayan a t = m(7a+1+2t, 2a). Failures: {bad}")
sys.exit(1 if bad else 0)
