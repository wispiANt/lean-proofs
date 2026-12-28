module

public import FixedProof.Corner.MainOne

@[expose] public section

/-!
# Frankl's conjecture near the corner `t = 0`, `k = (1 - 1/r) n`

A family of `k`-subsets of `[n]` is *r-wise t-intersecting* if any `r` members, repetition allowed, have at least
`t` common points. The *Frankl family* of index `i` on a set `M` of `t + r i` points consists of the `k`-sets that
miss at most `i` points of `M`. For `r ≥ 3` there is a `C` such that for `t ≥ C`, `n + t < 2k`, `k ≤ (1 - 1/r) n` and
`t (r (n - k) - n + 2 t) ≥ C n log t` the largest r-wise t-intersecting families are exactly the Frankl families of
maximum size. `C` is not computed.

The same for `r` different families: `D 1, ..., D r` are nonempty families of `d`-subsets of `[n]` (`d = n - k`, the
omitted sets), and every choice of one member from each has a union of at most `n - t` points. If `h` and `σ` below are
small then a tuple with the largest product of sizes consists of `r` equal families, all `d`-sets with at most `K` points
in a set `M` of `t + r K` points.

For `2k ≤ n + t + r - 3` the statement for one family is a theorem of Ma (Theorem 1.2). `corner_one_family_full` joins it.

This is a partial answer to a conjecture of P. Frankl (as stated in Ma, arXiv:2612.29659v1, p. 2).

The definitions are in `Ma/Bridge.lean` (one family) and `Corner/MainOne.lean` (r families).

Prior work:
* `r = 2`: Ahlswede and Khachatrian, The complete intersection theorem for systems of finite sets, 1997,
  10.1006/eujc.1995.0092.
* Ma, arXiv:2612.29659, Theorem 1.2: `2k ≤ n + t + r - 3`. Theorem 1.4: `r ≥ 180t`.
* Kupavskii and Shubin, arXiv:2612.36093.
* Frankl, Wang, Yang and Zhang, arXiv:2612.26851: the measure version on the cube, `r ≥ 5`.
* Equal `k`, `n ≥ 3k - t`, `r ≥ r₀` not explicit: Gupta, Mogge, Piga and Schülke, arXiv:2010.11928v2, Section 4, p. 11.
* `t = 1`, r families: Chang, Liu and Liu, arXiv:2607.21589v2, Theorems 1.8 and 1.9, and arXiv:2606.15618.
  Shimizu and Tokushige, arXiv:2609.33187.
* Problem 12.11 of Frankl and Tokushige, Extremal Problems for Finite Sets, AMS 2018, p. 75.
-/

open Finset

namespace FranklLarge

/-! ## Checks of the definitions -/

example : (frankl 2 0 (initial 4 1)).card = 3 := by decide +kernel
/-- Missing at most one of three points in `[5]`: `1 + 3 * 2` sets of size three. -/
example : (frankl 3 1 (initial 5 3)).card = 7 := by decide +kernel
/-- `r = 3`, `t = 1`, `k = 3`, `n = 4`: index 0 gives `C(3,2) = 3`, index 1 gives all four `3`-sets. -/
example : best 3 1 3 4 = 4 := by decide +kernel
example : best 3 1 2 4 = 3 := by decide +kernel
/-- `r = 2`, `t = 2`, index 1, `M = [4]`: any two `3`-subsets of `[4]` have two common points. -/
example : Admissible 2 2 3 (frankl 3 1 (initial 4 4)) := by unfold Admissible; decide +kernel
/-- Two `2`-subsets of `[4]` can be disjoint. -/
example : ¬ Admissible 2 1 2 (frankl 2 2 (initial 4 4)) := by unfold Admissible; decide +kernel

example : (omitted 2 0 (initial 4 1)).card = 3 := by decide +kernel
example : (omitted 2 1 (initial 5 3)).card = 7 := by decide +kernel
/-- all pairs with at most one point in `[4]`, `n = 4`, `t = 1`, `r = 3`, `K = 1`: none -/
example : (omitted 2 1 (initial 4 4)).card = 0 := by decide +kernel
/-- the four points of `[4]`: two of them leave two points -/
example : Feasible 2 1 2 (fun _ => omitted 1 1 (initial 4 4)) := by unfold Feasible; decide +kernel
example : ¬ Feasible 2 1 3 (fun _ => omitted 1 1 (initial 4 4)) := by unfold Feasible; decide +kernel

/-! ## Statements -/

/-- **The corner theorem, `r` different families.** For `r ≥ 3` there is a `σ₀ > 0` such that for all `t ≥ 3` and all
`n`, `d` with `n / r ≤ d ≤ n` and `small r n d t ≤ σ₀`: if the product of the sizes is maximal, then all families are
equal to the family of all `d`-sets with at most `K` points in `M`, for one `K` and one `M` with `t + r K` points. -/
theorem corner_families {r : ℕ} (hr : 3 ≤ r) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ n d t : ℕ, 3 ≤ t → d ≤ n → n ≤ r * d → small r n d t ≤ σ₀ →
      ∀ D : Fin r → Finset (Finset (Fin n)), IsMaxTuple r d t D →
        ∃ (K : ℕ) (M : Finset (Fin n)), M.card = t + r * K ∧ ∀ i, D i = omitted d K M := by
  exact Corner.families hr

/-- **The corner theorem, one family.** For `r ≥ 3` there is a `C` such that for `t ≥ C`, `n + t < 2k`,
`k ≤ (1 - 1/r) n` and `t (r (n - k) - n + 2 t) ≥ C n log t`: an r-wise t-intersecting family of `k`-subsets of `[n]`
has at most `best r t k n` members, this is attained, and equality holds exactly for the Frankl families of maximum
size. -/
theorem corner_one_family {r : ℕ} (hr : 3 ≤ r) :
    ∃ C : ℝ, ∀ t n k : ℕ, C ≤ t → n + t < 2 * k → r * k ≤ (r - 1) * n →
      C * n * Real.log t ≤ t * (r * ((n : ℝ) - k) - n + 2 * t) →
      (∃ F : Finset (Finset (Fin n)), Admissible r t k F ∧ F.card = best r t k n) ∧
      ∀ F : Finset (Finset (Fin n)), Admissible r t k F →
        F.card ≤ best r t k n ∧ (F.card = best r t k n ↔ IsBestFrankl r t k F) := by
  exact Corner.one_family hr

/-- **The same for all `k ≥ t`**, with Ma's theorem (arXiv:2612.29659, Theorem 1.2) for `2k ≤ n + t + r - 3`. -/
theorem corner_one_family_full {r : ℕ} (hr : 3 ≤ r) :
    ∃ C : ℝ, ∀ t n k : ℕ, C ≤ t → t ≤ k → r * k ≤ (r - 1) * n →
      C * n * Real.log t ≤ t * (r * ((n : ℝ) - k) - n + 2 * t) →
      (∃ F : Finset (Finset (Fin n)), Admissible r t k F ∧ F.card = best r t k n) ∧
      ∀ F : Finset (Finset (Fin n)), Admissible r t k F →
        F.card ≤ best r t k n ∧ (F.card = best r t k n ↔ IsBestFrankl r t k F) := by
  exact Corner.one_family_full hr

end FranklLarge
