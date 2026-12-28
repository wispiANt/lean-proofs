module

public import Joined.TailComparison

@[expose] public section

open Finset Window

namespace WindowRanks

private theorem sum_reciprocal_squares (b : ℕ) :
    (∑ j ∈ Icc 1 b, (1 : ℝ) / (j : ℝ)^2) ≤ 2 := by
  have hi : Icc 1 b = Ico 1 (b + 1) := by ext x; simp
  rw [hi, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have hstep (j : ℕ) : (1 : ℝ) / ((j : ℝ) + 1)^2 ≤
      2 * (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) := by
    have h₁ : 0 < (j : ℝ) + 1 := by positivity
    have h₂ : 0 < (j : ℝ) + 2 := by positivity
    rw [show (1 : ℝ) / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) =
      1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) by field_simp; ring]
    rw [mul_one_div]
    apply (div_le_div_iff₀ (sq_pos_of_pos h₁) (mul_pos h₁ h₂)).mpr
    nlinarith only [mul_nonneg (show 0 ≤ (j : ℝ) by positivity) h₁.le]
  have hTel (n : ℕ) :
      (∑ j ∈ range n, ((1 : ℝ) / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2))) =
        1 - 1 / ((n : ℝ) + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.cast_succ]
      ring_nf
  calc
    _ ≤ ∑ j ∈ range b, 2 * (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) := by
      apply sum_le_sum
      intro j _
      push_cast
      simpa only [add_comm 1 (j : ℝ)] using hstep j
    _ ≤ _ := by
      rw [← mul_sum, hTel]
      linarith only [show 0 ≤ (1 : ℝ) / ((b : ℝ) + 1) by positivity]

/-- A band with mass (gamma b W_0/r) contains a rank whose
acceptance is at least (gamma b e^{-ell j}/(4rj^2)). This is
the weighted rank choice in §23.1(iii). -/
theorem dense_band_rank_witness {a : Parameters} (v : Split a) (D : Family a.n)
    (b : ℕ) (hb : 0 < b) (hr : 0 < a.r) (γ : ℝ) (hγ : 0 < γ)
    (hW₀ : 0 < v.W 0)
    (hW : ∀ j ∈ Icc 1 b, v.W j ≤ v.W 0 * Real.exp (v.ell * j))
    (hMass : γ * b * v.W 0 / a.r ≤ ∑ j ∈ Icc 1 b, v.W j * v.p D j) :
    ∃ j ∈ Icc 1 b, γ * b * Real.exp (-(v.ell * j)) / (4 * a.r * (j : ℝ)^2) ≤ v.p D j := by
  classical
  by_contra! H
  let A := γ * (b : ℝ) * v.W 0 / (a.r : ℝ)
  have hr₀ : (0 : ℝ) < a.r := by exact_mod_cast hr
  have hA : 0 < A := by unfold A; positivity
  have hpoint (j : ℕ) (hj : j ∈ Icc 1 b) :
      v.W j * v.p D j ≤ (A / 4) * (1 / (j : ℝ)^2) := by
    have hk : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j from (mem_Icc.mp hj).1)
    have hp : 0 ≤ v.p D j := by unfold Split.p; positivity
    have hw : 0 ≤ v.W 0 * Real.exp (v.ell * j) := by positivity
    calc
      _ ≤ (v.W 0 * Real.exp (v.ell * j)) *
          (γ * b * Real.exp (-(v.ell * j)) / (4 * a.r * (j : ℝ)^2)) :=
        mul_le_mul (hW j hj) (H j hj).le hp hw
      _ = _ := by
        unfold A
        rw [Real.exp_neg]
        field_simp [hk.ne', hr₀.ne', (Real.exp_pos _).ne']
  have hsum : (∑ j ∈ Icc 1 b, v.W j * v.p D j) ≤ A / 4 * 2 := by
    calc
      _ ≤ ∑ j ∈ Icc 1 b, (A / 4) * (1 / (j : ℝ)^2) := sum_le_sum hpoint
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_reciprocal_squares b) (by positivity)
  change A ≤ ∑ j ∈ Icc 1 b, v.W j * v.p D j at hMass
  linarith only [hMass, hsum, hA]

end WindowRanks
