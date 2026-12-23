# The ratio of maximum to minimum degree in maximal intersecting families

Let M(n,r) be the largest ratio of maximum to minimum degree in a maximal intersecting family of r-subsets of [n] that covers [n], where 2 ≤ r and 2r ≤ n. Zoltán Lóránt Nagy, Lale Özkahya, Balázs Patkós and Máté Vizer conjectured that M(n,r) has order n whenever r = o(n). This package proves in Lean that the conjecture is false, for example for r = ⌊√n⌋. For each fixed r ≥ 2 its conclusion is true. The package also gives the size of the excess over n − r + 1 and shows that M(n,r) is eventually exactly linear in n for each fixed r ≥ 4.

**Source.** [*On the ratio of maximum and minimum degree in maximal intersecting families*](https://doi.org/10.1016/j.disc.2012.10.007), Discrete Math. 313 (2013), 207–211, Conjecture 2.3 on p. 209. It is on p. 4 of [arXiv:1109.1079v1](https://arxiv.org/abs/1109.1079v1): "If r = o(n) holds, then the order of magnitude of M(n, r) is Θ(n)."

## Results

Write E(n,r) = M(n,r) − (n − r + 1). The nine Comparator targets are in the namespace `DegreeRatio`.

| Target | Statement |
|---|---|
| `not_conjecture23` | Conjecture 2.3 is false. |
| `superlinear_sqrt` | ⌊√n⌋ = o(n), and M(n,⌊√n⌋)/n → ∞ along all n. |
| `fixed_rank_theta` | For each fixed r ≥ 2, M(n,r) = Θ(n). |
| `construction` | For r ≥ 4 and n ≥ C(r+1,2) − 2, some admissible family has a point of degree 3 and a point of degree 3(n−r+1) + (r−3)!(r−2)³. |
| `M_le` | For r ≥ 2 and n ≥ 2r, M(n,r) ≤ n − r + 1 + r^r. This bound comes from the source. |
| `excess_log` | For r ≥ 4 and n ≥ 8r, E(n,r) > 0 and L − 4r ≤ log E(n,r) ≤ L + r, where L = r log min(r, n/r). |
| `eventually_exact` | For each r ≥ 4 there is a positive rational C with M(n,r) = n − r + 1 + C for every n ≥ 2r^(r+1). |
| `isGreatest_M` | For r ≥ 2 and n ≥ 2r there are finitely many ratios and M(n,r) is the largest. |
| `minDegree_pos` | On a nonempty ground set every admissible family has positive minimum degree, so no ratio divides by zero. |

**Limits.** The value of the constant C is not given, and Lean does not prove that it can be computed. The lower bound on log E is positive only when min(r, n/r) > e⁴, about 54.6. The bounds determine the leading term of log E when min(r, n/r) → ∞. They do not determine E up to a constant factor. The companion problem on the smallest ratio m(n,r) is not treated.

**Reading of the conjecture.** `Conjecture23` ranges over every function r(n) with 2 ≤ r(n) and 2r(n) ≤ n for all large n and r(n) = o(n). Sublinearity already implies 2r(n) ≤ n eventually. For r ≤ 1 and n ≥ 2 no admissible family exists, so those ranks are excluded. Lean's totalized value of M on the empty class has no effect on this claim. The constants in Θ may depend on the function r(n).

## Earlier work

**The disproof already follows from earlier work.** The papers below do not state it. The deductions are ours and are not formalized.

- **Nagy, Özkahya, Patkós and Vizer** give an example with exponential ratio at n = 2r (p. 210). A direct extension of it to n ≥ 2r already makes M(n,r)/n unbounded when r → ∞ and n grows more slowly than 4^r/√r. The extension is an instance of Lemma 8 of B. Barber, [arXiv:1203.4188v2](https://arxiv.org/abs/1203.4188v2).
- **K. Majumder**, [arXiv:1411.1480v2](https://arxiv.org/abs/1411.1480v2), Theorem 2.11(a), is a composition theorem for maximal intersecting families. Applied to projective planes and Erdős–Lovász families it implies the disproof for r → ∞, r = o(n) and n ≤ 2^(cr), for a suitable constant c > 0. Together with the source's upper bound and the layer size bound it gives log M(n,r) ∼ r log min(r,n/r) when r = o(n) and n ≤ 2^(o(r)).

The proof here also uses earlier ideas.

- The counting argument for Theorem 1.1(i) yields `M_le`. The theorem states the weaker bound n + r^r. Theorem 1.1(ii) already gives the linear lower order for sublinear ranks r ≥ 3 in the common range n > 2r+2. At rank two a star suffices. Thus fixed-rank linear order also follows immediately.
- The family with (r−3)! members through one point is due to **P. Erdős and L. Lovász**, as presented by **P. Frankl and A. Kupavskii**, [arXiv:2106.05344v3](https://arxiv.org/abs/2106.05344v3), Example 6.
- The majority step used for `excess_log` is a case of Majumder's composition.

The package adds a three-group construction with outside points of degree exactly 3 for arbitrarily large n, one estimate with explicit constants for all r ≥ 4 and n ≥ 8r, and the exact form for r ≥ 4 and n ≥ 2r^(r+1). We make no claim that any of these results is new.

## Proof idea

1. Take a monotone self-dual property of subsets: exactly one of a set and its complement wins. For n ≥ 2r, if each winning set contains a winning set of size at most r, then all winning r-sets form a maximal intersecting family.
2. Start with the Erdős–Lovász system of rank r − 3 and add three groups of r − 2 points and a remainder. A set wins if it wins the old system and meets every group, or contains a group and the marked point z, or contains a group and meets every group.
3. A remainder point then has degree exactly 3, while z has degree 3(n−r+1) + (r−3)!(r−2)³. Their ratio gives the disproof.
4. For smaller n use a majority of several smaller Erdős–Lovász systems. This gives the lower bound for all n ≥ 8r. The upper bound comes from the source's count and from M ≤ C(n,r).
5. For fixed r and large n, an optimal family is described by its minimal covers, which occupy a bounded set of points. The same pattern works for every larger n, so the excess is constant.

[The informal proof](informal-proof.md) follows the Lean argument in detail.

## Files

- `Challenge.lean`: the definitions and the nine statements, with deliberate proof placeholders.
- `Solution.lean`: the same statements, proved from the library.
- `DegreeRatio/`: `Defs` repeats the definitions. `Basic` treats relabelling and families given by a monotone property. `System` and `Groups` give the construction. `Upper` proves the source's bound. `Disproof`, `Growth` and `Exact` prove the main results. `Fidelity` checks the definitions, including `admissible_iff_maximal`: for r > 0, `Admissible` means an intersecting r-uniform family with full support that is inclusion-maximal among intersecting r-uniform families.

## Related formalizations

[PaperLib](https://github.com/google-deepmind/formal-papers/blob/bad099820035dac0f20e8ee86ef297a3174c1c3e/PaperLib/Combinatorics/SetFamily/MaximalIntersecting.lean) gives a basis theorem and a layer bound that together yield the count in Claim 2.1 of Nagy et al. The degree estimate also needs a fibre count. [ChvatalSAT](https://github.com/google-deepmind/formal-papers-2026/blob/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2608.06432/Papers/arxiv_2608_06432/ChvatalSAT.lean) gives a related test for maximality by disjoint witnesses. Neither comparison establishes a formal proof of the ratio bounds. No code from these files is used here.

## Provenance

| Files | Origin |
|---|---|
| `Challenge.lean`, `Solution.lean`, `DegreeRatio.lean`, `DegreeRatio/` | Written for this project. No code was copied from other projects. |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `comparator.json` | The usual configuration of this repository, adapted to these modules and targets. |

The only direct dependency is [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) (Apache-2.0). It is imported, not copied.

## Verify

From this folder, using the pinned toolchain (`leanprover/lean4:v4.36.0`, Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, pinned in `lake-manifest.json`):

```sh
lake exe cache get
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs):

```sh
scripts/check-challenge.sh maximal-intersecting-degree-ratio
python3 -I scripts/axiom-probe.py maximal-intersecting-degree-ratio
scripts/verify-comparator.sh maximal-intersecting-degree-ratio
```

The nine theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The deliberate `sorry`s are confined to `Challenge.lean`. [Comparator](https://github.com/leanprover/comparator), run with `comparator.json`, checks that `Solution.lean` proves exactly the Challenge statements with these axioms and replays the proofs with the Lean kernel, NanoDa and con-ron.

## AI disclosure

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

Claude Opus 5.6 prepared the package for publication.

The Lean formalization was independently reviewed by Claude Opus and GPT-6.3 Astra. The Opus reviewer used Claude Opus 5.6 in a separate session from the port.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. Opus reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Astra reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs.

Only comments in Challenge, Defs, System and Exact changed in those inputs. They clarify the rank restrictions, the counterexample and the scope of library declarations. The statements, proofs and build settings are unchanged. The reviewers checked the Lean files and documentation against the sources and inspected recorded verification results. Earlier development checks and the port were separate from these reviews. There has been no human mathematical review.
