module

public import Joined.PolynomialStart

@[expose] public section

open Finset Window

namespace WindowRanks

/-- A geometric series with exponent c/s costs at most one plus s/c. -/
theorem short_exponential_series (c s : ℝ) (hc : 0 < c) (hs : 0 < s)
    (L T : ℕ) :
    (∑ j ∈ Ico L T, Real.exp (-(c * (j : ℝ) / s))) ≤
      (1 + s / c) * Real.exp (-(c * (L : ℝ) / s)) := by
  let x := Real.exp (-(c / s))
  have hx : 0 < x := Real.exp_pos _
  have hx' : x < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hc hs))
  have hgap : 1 / (1 + s / c) ≤ 1 - x := by
    have h := Real.add_one_le_exp (c / s)
    have H : x ≤ 1 / (1 + c / s) := by
      unfold x
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith only [h])
    have he : 1 - 1 / (1 + c / s) = 1 / (1 + s / c) := by
      field_simp
      ring
    linarith only [H, he]
  have hbound : (∑ i ∈ range (T - L), x^i) ≤ 1 + s / c := by
    have hg := geom_sum_mul_neg x (T-L)
    have hh := mul_le_mul_of_nonneg_left hgap
      (show 0 ≤ ∑ i ∈ range (T - L), x^i by positivity)
    rw [mul_one_div] at hh
    have hh' : (∑ i ∈ range (T - L), x^i) / (1 + s / c) ≤ 1 := by
      linarith only [hg, hh, pow_nonneg hx.le (T-L)]
    simpa only [one_mul] using (div_le_iff₀ (show 0 < 1 + s / c by positivity)).mp hh'
  rw [sum_Ico_eq_sum_range]
  calc
    _ = Real.exp (-(c * (L : ℝ) / s)) * ∑ i ∈ range (T - L), x^i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      unfold x
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      push_cast
      congr 1
      ring
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le

/-- Sum the pointwise exponential estimates before the plateau and use
one tail comparison at or after the plateau. The post-window remainder
is covered by starting the comparison at J, unless the slice ends there. -/
theorem exponential_tail_from_comparison {a : Parameters} (v : Split a) (D : Family a.n)
    (L N J : ℕ) (c s C' d : ℝ) (hc : 0 < c) (hs : 1 ≤ s) (hC' : 0 ≤ C') (_hd : 0 < d)
    (hN : 0 < N) (hJ : J ≤ v.g) (hclip : N ≤ J ∨ J = v.g)
    (hpoint : ∀ j : ℕ, L < j → j < N →
      v.W j * v.p D j ≤ v.W 0 * Real.exp (-(c * (j : ℝ) / s)))
    (hTail : ∀ j : ℕ, N ≤ j → j ≤ J →
      v.upper D (j - 1) ≤ C' * Real.exp (-(d * a.r)) * v.lowerMissing D 0) :
    v.upper D L ≤ (1 + 1 / c) * v.W 0 * s * Real.exp (-(c * (L : ℝ) / s)) +
      C' * Real.exp (-(d * a.r)) * v.lowerMissing D 0 := by
  let T := max (L + 1) N
  have hT : 0 < T := by unfold T; omega
  have hTL : L < T := by unfold T; omega
  have hNT : N ≤ T := le_max_right _ _
  have hnon : 0 ≤ C' * Real.exp (-(d * a.r)) * v.lowerMissing D 0 := by
    unfold Split.lowerMissing density
    positivity
  have hhigh : v.upper D (T - 1) ≤ C' * Real.exp (-(d * a.r)) * v.lowerMissing D 0 := by
    by_cases H : T ≤ J
    · exact hTail T hNT H
    · have Hb : J ≤ T - 1 := by omega
      rcases hclip with hNJ | hEq
      · exact (upper_antitone v D (show J - 1 ≤ T - 1 by omega)).trans (hTail J hNJ le_rfl)
      · rw [upper_eq_sum_nat_rank_mass, Ioc_eq_empty (not_lt.mpr (hEq ▸ Hb)), sum_empty]
        exact hnon
  have hsplit : Ioc L v.g =
      Ico (L + 1) (min T (v.g + 1)) ∪ Ioc (T - 1) v.g := by
    ext j
    simp only [mem_Ioc, mem_Ico, mem_union, lt_min_iff]
    omega
  have hdisj : Disjoint (Ico (L + 1) (min T (v.g + 1))) (Ioc (T - 1) v.g) := by
    apply disjoint_left.mpr
    intro j h₁ h₂
    have hlt := (mem_Ico.mp h₁).2.trans_le (min_le_left _ _)
    have hlt' := (mem_Ioc.mp h₂).1
    omega
  have hlower : ∑ j ∈ Ico (L + 1) (min T (v.g + 1)), v.W j * v.p D j ≤
      (1 + 1 / c) * v.W 0 * s * Real.exp (-(c * (L : ℝ) / s)) := by
    calc
      _ ≤ ∑ j ∈ Ico (L + 1) (min T (v.g + 1)), v.W 0 *
          Real.exp (-(c * (j : ℝ) / s)) := by
        apply sum_le_sum
        intro j hj
        have hh := mem_Ico.mp hj
        apply hpoint j (by omega)
        have hJT := hh.2.trans_le (min_le_left _ _)
        unfold T at hJT
        omega
      _ ≤ v.W 0 * ((1 + s/c) * Real.exp (-(c * ((L+1 : ℕ) : ℝ) / s))) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (short_exponential_series c s hc (by linarith only [hs]) _ _)
          (by unfold Split.W; positivity)
      _ ≤ _ := by
        have hcoef : 1 + s / c ≤ (1 + 1/c) * s := by
          rw [add_mul, one_mul, one_div_mul_eq_div]
          linarith only [hs]
        have hExp : Real.exp (-(c * ((L+1 : ℕ) : ℝ) / s)) ≤ Real.exp (-(c * (L : ℝ) / s)) := by
          apply Real.exp_le_exp.mpr
          apply neg_le_neg
          apply div_le_div_of_nonneg_right _ (by linarith only [hs])
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ L) hc.le
        have h0 : 0 ≤ v.W 0 := by unfold Split.W; positivity
        calc
          _ ≤ v.W 0 * (((1 + 1/c) * s) * Real.exp (-(c * (L : ℝ) / s))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hcoef hExp (by positivity) (by positivity)) h0
          _ = _ := by ring
  rw [upper_eq_sum_nat_rank_mass, hsplit, sum_union hdisj, ← upper_eq_sum_nat_rank_mass]
  exact add_le_add hlower hhigh

end WindowRanks
