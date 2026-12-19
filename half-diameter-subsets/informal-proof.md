# Half-diameter subsets: Conjecture 21 of Dumitrescu–Lángi is false

**Setting.** For a finite planar set X of diameter 1, let g(X) be the largest size of a subset
avoiding every distance in (1/2, 1], that is, a subset of diameter at most 1/2. Let g(n) be the
minimum of g(X) over n-point sets X of diameter 1. Dumitrescu and Lángi
([Avoiding Distances, arXiv:2610.24803v2](https://arxiv.org/abs/2610.24803v2) [3], Theorem 16) prove
g(n) ≥ n/7 and give an example with g(n) ≤ ⌈n/6⌉. Their Conjecture 21 states g(n) = n/6 − O(1).

**Theorem.** For every n ≥ 2, g(n) ≤ ⌈(n+1)/7⌉ = ⌊n/7⌋ + 1. Hence Conjecture 21 is false.

With the paper's lower bound (Theorem 16, not formalized here) this gives g(n) = ⌈n/7⌉ when 7
does not divide n, and g(n) ∈ {n/7, n/7 + 1} when it does. The lower bound ⌈n/7⌉ also follows
from Theorem 3 of Bezdek and Henderschedt [2], since a disc of radius 1/4 has diameter 1/2.
Bateman and Erdős [1] proved that no 7 points have all their distances in (1/2, 1], so g(7) = 2.
For k ≥ 2 these bounds leave g(7k) ∈ {k, k + 1}. Shmalo's Theorem A [4] settles the related
disc problem, N_{7k}(1/4) = k for k ≥ 2. An upper bound for points in a disc does not by itself bound the
size of every half-diameter subset.

The construction is an elementary variant of known examples. At n = 6 (k = 1) it is the
pentagon with a centre point, which is the paper's example and the n = 6 example of [2]. At
n = 7k − 1 with k ≥ 2, Example 2 of [2] (v2, Section 3, Case 3) already has the same regular odd
rim (6k − 1 points evenly spaced on a circle of radius 1/2) and the same number k of central
points (on a small circle). Its rim diameter is strictly smaller than twice its radius, so
taking the central cluster sufficiently small separates every central point from every rim
point by more than half the configuration diameter. We show that every subset of diameter at most half the configuration diameter has at most k points, then thin the configuration to arbitrary n.
This is not a claim of priority.

## 1. The configuration (k ≥ 1)

Let m = 6k − 1 and put the m vertices ζ^j (ζ = e^{2πi/m}, 0 ≤ j < m) on the unit circle.
Two vertices at cyclic separation d (1 ≤ d ≤ (m−1)/2 = 3k − 1) are at distance 2 sin(πd/m).

- **Diameter.** The largest such distance is D = 2 sin(π(3k−1)/(6k−1)). Since m is odd,
  (3k−1)/m < 1/2, so D < 2.
- **Long chords.** If k ≤ d ≤ 3k − 1, then π/6 < πk/m ≤ πd/m < π/2, because k/(6k−1) > 1/6.
  So the chord exceeds 2 sin(π/6) = 1. In particular D > 1, and every chord at separation at
  least k exceeds 1 > D/2.

Let ε = min((1 − D/2)/2, D − 1) > 0 and add the k points jε/k (0 ≤ j < k) on the real axis.
The set X has 7k − 1 points.

- A centre-to-vertex distance lies in [1 − ε, 1 + ε]. Since ε < 1 − D/2 it exceeds D/2,
  and since ε ≤ D − 1 it is at most D.
- The cluster has diameter below ε < D.

So diam X = D.

## 2. The cap

Let Y ⊆ X have diameter at most D/2. By the bullets above, Y does not mix cluster points and
vertices. If Y lies in the cluster, |Y| ≤ k. Otherwise every two vertices of Y are at cyclic
separation below k. Let a be the least index in Y and lift each index below a + k by m (for a
wrap-around). The lifted indices differ pairwise by less than k, so they lie in a half-open
interval of k consecutive integers, and |Y| ≤ k.

So every subset of X of diameter at most diam(X)/2 has at most k points.

## 3. All n, and the refutation

Given n ≥ 2, let k = ⌈(n+1)/7⌉, so 7k − 1 ≥ n, and take any n points X' ⊆ X. A subset of
diameter at most diam(X')/2 also has diameter at most diam(X)/2, so it has at most k points.
Since n ≥ 2, diam(X') > 0; scale X' to diameter 1. In a set of diameter 1, avoiding (1/2, 1]
means having diameter at most 1/2, so g(n) ≤ k.

If g(n) ≥ n/6 − C for all large n, then at n = 7k − 1 we get (7k − 1)/6 − C ≤ k, that is
k ≤ 6C + 1, false for large k. So no eventual lower bound n/6 − C holds, and in fact
n/6 − g(n) ≥ n/42 − O(1).

## Lean

`DL21.construction` (Section 1–2), `DL21.all_sizes` and `DL21.upper_bound` (Section 3), and
`DL21.disproof` (the refutation). The plane is ℂ with its Euclidean distance.

## Checks

The Lean proof is checked by Lean's kernel, NanoDa and con-ron (Comparator). A separate AI read
(Claude Opus 5.5) checked the statement against the paper and recomputed the configuration for
k = 1..8 at 50-digit precision, finding a largest half-diameter subset of exactly k points each
time. A later Claude Opus 5.5 read of the whole Lean proof against the paper and this proof
found it faithful, and two GPT-6.3 Astra literature reads checked the sources. No human
review.

## References

1. P. Bateman and P. Erdős, Geometrical extrema suggested by a lemma of Besicovitch, Amer.
   Math. Monthly 58 (1951), 306–314, [doi:10.1080/00029890.1951.11999682](https://doi.org/10.1080/00029890.1951.11999682).
2. A. Bezdek and O. Henderschedt, Shrinking the Jung radius: Maximizing partial coverage of
   finite point sets, [arXiv:2407.03553v2](https://arxiv.org/abs/2407.03553v2), Theorem 3.
3. A. Dumitrescu and Z. Lángi, Avoiding Distances,
   [arXiv:2610.24803v2](https://arxiv.org/abs/2610.24803v2), Theorem 16 and Conjecture 21
   (Conjecture 22 in v1).
4. Y. Shmalo, Exact values in a fractional Jung problem, Zenodo (2026),
   [doi:10.5281/zenodo.24614847](https://doi.org/10.5281/zenodo.24614847), Theorem A.
