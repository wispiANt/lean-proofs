# Most frequent sizes of iterated sumsets: answers to Questions 1 and 2 of Awan et al.

**Theorem.** Let A range over the k-element subsets of {1,…,q}, let hA be its h-fold sumset, put M(t) = C(t+k−1, k−1) and P_ℓ = M(h) − M(ℓ−1) for 0 ≤ ℓ < h (with M(−1) = 0), and let f_q(v) count the A with |hA| = v. A is a B_h-set when |hA| = M(h).

- **Improved frequency bound** (`Sumsets.improved_frequency`). For every k ≥ 4 there is a positive integer c_k such that, for all h ≥ 2 and q > c_k h^(2k−4), the values P_0, …, P_(h−1) are distinct and each is strictly more frequent than every value outside this list. So the h most frequent values of |hA| are exactly P_0, …, P_(h−1); the list is not ranked.
- **Sharp threshold** (`Sumsets.sharp_threshold`). For every k ≥ 4 and all natural sequences h(n), q(n) with q(n) → ∞, the proportion of B_h-sets tends to 1 if and only if h = o(q^(1/(k−2))).
- **Question 2 counterexample** (`Sumsets.counterexample`). For h = 2 and k = 4, let U(q) count the A with |A+A| < 10 and F(q) = q·U(q)/C(q,4), which is q(1 − |B_(2,4)(q)|/C(q,4)) for q ≥ 4. For every n ≥ 3, F(12n) < F(12n+1) > F(12n+2), so F is neither eventually nondecreasing nor eventually nonincreasing.

**Source.** S. A. Awan, S. J. Miller, L. Nguyen, S. Senger and E. Wong, [*Gaps in the Most Frequent Sizes of Integer Sumsets*](https://arxiv.org/abs/2611.07303v2), arXiv:2611.07303v2 (2026). For fixed k ≥ 3 and h = h(q) ≥ 2 satisfying h = o(q^(1/(2k−1))), Corollary 4.1 gives P_0, …, P_(h−1) as the h most frequent values for all sufficiently large q. Remark 4.2 gives the explicit sufficient condition q > 2^k k! h (2h+1)^(2k−2).

- **Question 1** asks: "Can this bound be improved? How fast can h grow with q while the conclusion still holds?" The first target improves the exponent of h from 2k−1 to 2k−4 for k ≥ 4 only, with one constant c_k for all h. That constant is explicit but large, so small cases do not improve. The package does not treat k = 3 or establish optimality for k ≥ 4. As a consequence, Corollary 4.1 holds for k ≥ 4 whenever q → ∞, h ≥ 2 eventually and h = o(q^(1/(2k−4))): the library proves eventual strict separation from all unlisted values in this form (`Sumsets.Packing.gap_pattern_little_o`, not a Comparator target), and the vendored `P_strictAnti` and `gap_pattern_differences` give distinctness and the gaps. The second target settles a related growth question for k ≥ 4: the B_h proportion tends to 1 exactly when h = o(q^(1/(k−2))). Question 1 asks about the entire list of frequent values; how fast h can grow for the whole list is not determined.
- **Question 2** asks whether q(1 − |B_(h,k)(q)|/C(q,k)) converges for every k ≥ 4, what its limit is, and whether it is eventually monotone. The third target answers the monotonicity part, negatively, for (h,k) = (2,4) only. It says nothing about convergence or the limit.

Earlier work:

- Nathanson ([Integers 26A (2026) A18](https://doi.org/10.5281/zenodo.23018242), Problem 5) observed the triangular gaps for |A| = 4.
- Senger ([arXiv:2511.03008](https://arxiv.org/abs/2511.03008), Theorem 2) proved them for k = 4.
- Shin ([arXiv:2609.01690](https://arxiv.org/abs/2609.01690)) proves the following. For fixed k ≥ 3 and h ≥ 2, Theorem 11.6 gives frequency κ_(k,r) q^(k−1) + O_(h,k)(q^(k−2)) for the size M(h) − M(h−r), 2 ≤ r ≤ h. The maximum M(h) has frequency C(q,k) − K_(h,k) q^(k−1) + O_(h,k)(q^(k−2)), and every other size has frequency O_(h,k)(q^(k−2)). Here K_(h,k) = Σ_r κ_(k,r), and each κ_(k,r) sums the relative normalized volumes of the sections of the ordered chamber 0 < x_1 < … < x_k < 1 by the relation hyperplanes, over primitive directions modulo sign. So the limit in Question 2 exists for fixed (h,k) and equals k!·K_(h,k) (Corollary 11.14). Proposition 11.8 gives K_(h,k) ∼ I_k h^(k−2)/(2ζ(k−1)) as h → ∞, and Remark 11.13 names q ≍ h^(k−2) as the natural critical scale and says the error terms are not uniform enough for a joint regime. These results fix h before q → ∞; they give neither the joint threshold of the second target, nor the uniform bound of the first, nor eventual monotonicity.
- The public repository [kolinhuang0427/open-math-results](https://github.com/kolinhuang0427/open-math-results/tree/f4fea05c78ea954ace0f1d51da6c9c189e68ccf0/targets/awan-2611.07303-q2) (commit f4fea05c, 28 November 2026) reports an informal answer to Question 2 with Python checks and no Lean proof for this target. It claims fixed-(h,k) convergence, a volume formula for the limit, and counterexamples to eventual monotonicity of q times the non-B_h proportion at (h,k) = (3,3) and (2,4). For (2,4) it claims an increase from q to q+1 at every even q ≥ 6 and a decrease at every odd q ≥ 71. We did not use it and make no novelty claim for the (2,4) counterexample.
- The repository [slowjamz66/threefold-sumset-threshold](https://github.com/slowjamz66/threefold-sumset-threshold/blob/b0d852e9d0c3986bd7298d6f42f5052fee15c077/README.md) (30 November 2026) reports q_0(3,4) = 16 for the single pair (h,k) = (3,4) of Question 1.
- For the first two targets we found no earlier proof. This is not a claim of priority.

See section 9 of [the informal proof](informal-proof.md).

**Proof idea.**

1. *Packing.* Assume q ≥ 2h². A tuple where two coefficient vectors of Awan et al. vanish is charged to a reduced pair (u, v) of short integer rows with sup norms U ≤ V and largest 2×2 minor D. Minimality gives UV ≤ 2D, and the pair maps ℤ^k onto ℤ². Bounded lifts then show that the common zeros in [1,q]^k number O(q^(k−2)/(UV)). Each pair generates at most 81h²/(UV) short combinations, and there are O(r^(k−2)) short rows of norm r. Summing gives O(q^(k−2) h^(2k−4)) such tuples.
2. *Lower bounds.* For each weight 2 ≤ s ≤ h, s explicit primitive rows of weight s give ≫ q^(k−1) tuples. Subtracting the packing bound leaves tuples with exactly one relation, where Awan et al.'s gap lemma gives |hA| = P_(h−s+1). Off-list sizes need two relations. Together these give the first target.
3. *Threshold.* For h ≥ k, a weighted count of the rows (−Σx_i, x_1, …, x_(k−1)) gives ≫ q^(k−1) h^(k−2) incidences of weight at least 2, so the non-B_h proportion is ≍ h^(k−2)/q for h ≥ k and q ≥ C_k h^(k−2). Beyond that range, truncate h, since failures are monotone in h. This gives the second target for arbitrary sequences.
4. *Counterexample.* In gap coordinates, |A+A| < 10 means one of five linear relations. Inclusion–exclusion and two recurrences give exact cubic counts of U on the residues 0, 1, 2 mod 12. After clearing positive denominators, the first of the two consecutive differences of F has a positive polynomial numerator and the second a negative one, for n ≥ 3.

See [the informal proof](informal-proof.md).

**Files.**
- `Challenge.lean`: verbatim copies of the five definitions it needs from Awan's formalization (`kSubsets`, `M`, `Mpred`, `P`, `sizeCount`), the three statements as propositions, and three theorems with deliberate `sorry` placeholders. It imports only Mathlib.
- `Solution.lean`: the same three theorems, proved from the library. It imports `Sumset/Statements.lean`, which repeats the three propositions over the vendored definitions.
- `Sumset.lean` and `Sumset/`: the proof library. `Lattice` and `Reduction` handle the integer row reduction; `Lifts`, `Zeros`, `Shells` and `Packing` the zero counts and the packing bound; `Transfer` and `Witnesses` the passage from incidences to sets and the lower bounds; `Finite` the first target; `Probability`, `Limits` and `Threshold` the second; `Gaps`, `Counts`, `Polynomials`, `Peaks` and `QuestionTwo` the third.
- `RequestProject/`: five modules (`Defs`, `Prelim`, `Counting`, `Construction`, `MainTheorem`) of Awan's Lean formalization, vendored from the paper's arXiv v2 ancillary files (see Attribution).

The three Comparator targets, all in the namespace `Sumsets`:

| Target | Statement |
|---|---|
| `improved_frequency` | ∀ k ≥ 4, ∃ c > 0, ∀ h ≥ 2, ∀ q > c·h^(2k−4): P_0, …, P_(h−1) are distinct and f_q(y) < f_q(P_ℓ) for every ℓ < h and every y outside the list |
| `sharp_threshold` | ∀ k ≥ 4, ∀ h, q : ℕ → ℕ with q → ∞: f_q(M(h))/C(q,k) → 1 ⟺ h = o(q^(1/(k−2))) |
| `counterexample` | with U, F as above: F(12n) < F(12n+1) and F(12n+2) < F(12n+1) for n ≥ 3, and F is not monotone or antitone on any [N, ∞) |

The library also proves the exact counts U(12n) = n(576n² − 318n + 47), U(12n+1) = 3n(192n² − 58n + 3) and U(12n+2) = n(6n − 1)(96n + 11) for every n ≥ 0 (`Sumsets.Four.count0`, `count1`, `count2`), and identifies F with the quantity of Question 2 (`Sumsets.Four.F_eq_scaled_loss`).

## Verify

From this folder, using the pinned toolchain (`leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`, commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`, pinned in `lake-manifest.json`):

```sh
lake exe cache get
lake build
```

The three Solution theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The deliberate `sorry`s are confined to `Challenge.lean`. [Comparator](https://github.com/leanprover/comparator), run with `comparator.json`, checks that `Solution.lean` proves exactly the three Challenge statements with these axioms and replays the proofs with the Lean kernel, NanoDa and con-ron.

## Attribution

The definitions and the lemmas in `RequestProject/` are from Saad A. Awan's Lean formalization of the source paper. The authors write that part of the Lean code was written by Awan and part was generated by Aristotle, Harmonic's automated theorem prover. The five files are taken from the ancillary files of arXiv:2611.07303v2, distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). They are a snapshot of [github.com/sawan201/PolyMathJr_MSTD](https://github.com/sawan201/PolyMathJr_MSTD) at commit `b4bca0a4b8561b8d7ccbf77d9470715d1541c71c`; that GitHub repository states no license. Changes:

- `Defs.lean`: `import Mathlib` is replaced by the specific Mathlib modules it needs.
- `MainTheorem.lean`: one Mathlib import added.
- `Counting.lean`, line 114: `simpa [g] using this` replaced by `exact this`, for the newer toolchain.

All other declarations and proofs are unchanged. The modules `Main` and `Additional/` are not included. The five definitions in `Challenge.lean` are verbatim copies from `Defs.lean`. The rest of the package is under Apache-2.0.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

AI review covered the Lean statements and proofs.

No human mathematical review is claimed.

[Repository root](../)
