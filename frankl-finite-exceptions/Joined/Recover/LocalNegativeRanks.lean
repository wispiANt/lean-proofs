module

public import Joined.Recover.WidthRate

@[expose] public section

open Finset

namespace Window.Recover

/-- Negative-rank geometric sum, using only the lower bound on the
centered slope and an explicit cutoff in rescaled rank units. -/
theorem local_negative_geometric {v L h : ℝ} (hv : 0 < v) (hv' : v ≤ 1)
    (hL : v ≤ L) (J N : ℕ) (hJ : h ≤ v*J) :
    ∑ i ∈ range N, Real.exp (-L*((J+i : ℕ) : ℝ)) ≤ 2*Real.exp (-h)/v := by
  let q := Real.exp (-v)
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hv)
  have h₀ := width_exp_denominator hv.le hv'
  have hG : ∑ j ∈ range N, q^j ≤ 1/(1-q) := by
    simpa using (geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hq₀ hq₁)
  calc
    _ ≤ ∑ i ∈ range N, Real.exp (-v*((J+i : ℕ) : ℝ)) :=
      sum_le_sum fun i _ => Real.exp_le_exp.mpr (by
        have hh := mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (J+i))
        linarith only [hh])
    _ = Real.exp (-v*J)*∑ i ∈ range N, q^i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      push_cast
      rw [show -v*((J : ℝ)+i) = -v*J+(i : ℝ)*(-v) by ring,Real.exp_add,Real.exp_nat_mul]
    _ ≤ Real.exp (-h)*(1/(1-q)) := by
      exact mul_le_mul (Real.exp_le_exp.mpr (by linarith only [hJ])) hG
        (sum_nonneg fun i _ => pow_nonneg hq₀ _) (Real.exp_pos _).le
    _ ≤ _ := by
      have h : 1/(1-q) ≤ 2/v := by
        rw [div_le_div_iff₀ (by linarith only [hq₁]) hv]
        change v/2 ≤ 1-q at h₀
        linarith only [h₀]
      exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq (by ring)

end Window.Recover
