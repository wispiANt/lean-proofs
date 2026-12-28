module

public import StarProof.One.Main
public import StarProof.Near.Unit
public import StarProof.Near.Rows
public import StarProof.Sel.Main
public import StarProof.Part.PartFin
public import StarProof.LargeK.Stars
public import StarProof.LastStretch.Statement

@[expose] public section

/-!
# r-cross t-intersecting families of k-sets: the full t-star is best up to k = (r-1)n/r

For `r ≥ 100·t` and every `t ≤ k ≤ (r-1)n/r`, for every `n`, the full `t`-star, used for all families,
maximises the product of the sizes, and it is the only way to attain the maximum. The constant `100`
is not claimed to be best possible. This is a partial answer to P. Frankl and N. Tokushige, *Extremal
Problems for Finite Sets*, AMS 2018, Problem 12.10, p. 75.

Prior work:
* `t = 1`, products: Chang, Liu and Liu, arXiv:2607.21589v2, Theorem 1.9 (`k`-sets: Theorem 1.8,
  different sizes up to `(r-1)n/r`), and arXiv:2606.15618. Here `t = 1` is proved again for equal sizes.
* Shimizu and Tokushige, arXiv:2609.33187.
* One family, `r ≥ 180t`, `k ≤ (r-1)n/r`: Ma, arXiv:2612.29659, Theorem 1.4. Parts of the method (random
  blocks, exponential moments, induction for partitions) follow Ma's Section 7 and Appendix A.
* One family: Kupavskii and Shubin, arXiv:2612.36093.
* Equal `k`, `n ≥ 3k - t`, `r ≥ r₀` not explicit: Gupta, Mogge, Piga and Schülke,
  arXiv:2010.11928v2, Section 4, p. 11.
The lemma on right-shifted families used in the range `r(n-k) ≥ 1.3n` goes back to P. Frankl.

Proof of the common-star product bound. Cases: `n = k + 1` (`Near.star_unit`), `t = 1` (`One.star_one`),
`r(n-k) ≥ 1.35n`, or `1.3n` if `t ≥ 3` (`Near.star_rows`), and the rest, up to `r(n-k) = n` (`Sel.near_end`).
-/
open Finset

namespace UniformCross
open StarProofLargeK

/-- The full star of a `t`-set `T` is uniform, r-cross t-intersecting (used `r` times), and has
`C(n-t, k-t)` members. So the bound in the next theorem is attained. -/
theorem fullStar_attains {n k t : ℕ} (r : ℕ) (htk : t ≤ k) {T : Finset (Fin n)}
    (hT : T.card = t) :
    Uniform k (fun _ : Fin r => fullStar k T) ∧
      CrossIntersecting t (fun _ : Fin r => fullStar k T) ∧
      (fullStar k T).card = (n - t).choose (k - t) := by
  obtain ⟨h1, h2⟩ := star_cross r k hT
  exact ⟨h1, h2, by rw [card_star (by omega), hT]⟩

/-- **Common stars for `r ≥ 100t`.** Let `t ≥ 1`, `r ≥ 100t`, `t ≤ k` and `rk ≤ (r-1)n`, that is
`k ≤ (1 - 1/r)n`. For r-cross t-intersecting families of `k`-subsets of `[n]` the product of the sizes
is at most `C(n-t,k-t)^r`, with equality exactly when all families are the same full `t`-star.
There is no lower bound on `n`. The hypotheses force `k < n`. -/
theorem star_product {n k t r : ℕ} (ht : 1 ≤ t) (hr : 100 * t ≤ r) (htk : t ≤ k)
    (hk : r * k ≤ (r - 1) * n)
    (F : Fin r → Finset (Finset (Fin n))) (hU : Uniform k F) (hF : CrossIntersecting t F) :
    ∏ i, (F i).card ≤ (n - t).choose (k - t) ^ r ∧
      (∏ i, (F i).card = (n - t).choose (k - t) ^ r ↔
        ∃ T : Finset (Fin n), T.card = t ∧ ∀ i, F i = fullStar k T) := by
  obtain ⟨hkn, hrd⟩ := Sel.arith ht (by omega) htk hk
  by_cases hd : n = k + 1
  · exact Near.star_unit ht htk hd (by rw [show n - k = 1 by omega] at hrd; omega) hU hF
  rcases Nat.lt_or_ge t 2 with h1 | h2
  · obtain rfl : t = 1 := by omega
    exact One.star_one (by omega) htk (by omega) hrd hU hF
  by_cases hq : (t = 2 ∧ 135 * n ≤ 100 * (r * (n - k))) ∨ (3 ≤ t ∧ 130 * n ≤ 100 * (r * (n - k)))
  · exact Near.star_rows h2 hr htk hkn hq F hU hF
  obtain ⟨a1, a2⟩ := Sel.near_end h2 hr htk hk (by omega) (by omega) (by omega) F hU hF
  refine ⟨a1, a2, ?_⟩
  rintro ⟨T, hT, h⟩
  simp [h, card_star (show T.card ≤ k by omega), hT]

/-- **Partition theorem for different families.** Let `D 0, …, D (l-1)` be left-shifted families of
`u`-subsets of `[lu]`, `l ≥ 2`, `u ≥ 1`. Suppose that from each at most `0.60` of the `u`-sets are
missing, that the average missing proportion `h` is at most `0.02 + 0.24/(l-1)`, and that `20h` is at
most the average proportion, among the `u`-sets through the last point, of those in `D i` (stated here
with sums). Then `[lu]` has a partition into blocks `B i ∈ D i`. -/
theorem exists_rainbow_partition {l u : ℕ} (hl : 2 ≤ l) (hu : 1 ≤ u)
    (D : Fin l → Finset (Finset (Fin (l * u))))
    (hc : Uniform u D) (hs : ∀ i, LeftShifted (D i)) (hx : ∀ i, missing u (D i) ≤ 0.60)
    (hH : (∑ i, missing u (D i)) / l ≤ 0.02 + 0.24 / ((l : ℝ) - 1))
    (hK : 20 * ∑ i, missing u (D i) ≤ ∑ i, lastShare u (D i)) :
    ∃ B : Fin l → Finset (Fin (l * u)), (∀ i, B i ∈ D i) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ univ.biUnion B = univ := by
  exact Parts.partition_fin hl hu D hc hs hx hH hK

end UniformCross
