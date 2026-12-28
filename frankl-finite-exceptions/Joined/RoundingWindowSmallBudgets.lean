module

public import Joined.PairRoundingScales

@[expose] public section

open Window Filter
open scoped Topology

namespace WindowRanks

/-- Both predictable budgets vanish at the original short-window
scales. The square budget uses R²/K and the drift R/K; replacing
one factor R by S only decreases them. -/
theorem rounding_window_small_budgets (D : PairCutoffSequence) (c₁ : ℝ)
    (hc : 0 < c₁) (hD : D.Valid c₁) (S R : ℕ → ℝ)
    (hSR : ∀ᶠ i in atTop, 1 ≤ S i ∧ S i ≤ R i)
    (hR : LittleO R (fun i => (Split.pure (D.s.params i) (D.K i)).P)) :
    Tendsto (fun i => R i^2/(D.K i : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun i => S i/(D.K i : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun i => R i*S i/(D.K i : ℝ)+R i^2/(D.K i : ℝ)) atTop (𝓝 0) := by
  have hP (i : ℕ) : (Split.pure (D.s.params i) (D.K i)).P = Real.sqrt (D.K i : ℝ) := rfl
  have hSqr : Tendsto (fun i => R i^2/(D.K i : ℝ)) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro x hx
      exact Eventually.of_forall fun i => hx.trans_le (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    · intro x hx
      let ε := Real.sqrt (x/2)
      have hε : 0 < ε := Real.sqrt_pos_of_pos (by positivity)
      filter_upwards [hR ε hε,pair_window_room D c₁ hc hD 1] with i hi hRoom
      have hKi : 0 < (D.K i : ℝ) := by exact_mod_cast hRoom.2.1
      rw [hP,abs_of_nonneg (Real.sqrt_nonneg _)] at hi
      have H := pow_le_pow_left₀ (abs_nonneg _) hi 2
      rw [sq_abs,mul_pow,Real.sq_sqrt hKi.le] at H
      exact ((div_le_iff₀ hKi).mpr H).trans_lt (by
        rw [show ε^2 = x/2 from Real.sq_sqrt (by positivity)]
        linarith)
  refine ⟨hSqr,?_,?_⟩
  · refine squeeze_zero' ?_ ?_ hSqr
    · filter_upwards [hSR] with i hi
      exact div_nonneg (zero_le_one.trans hi.1) (Nat.cast_nonneg _)
    · filter_upwards [hSR] with i hi
      have h₁ : 1 ≤ R i := hi.1.trans hi.2
      exact div_le_div_of_nonneg_right (hi.2.trans (by
        nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (zero_le_one.trans h₁)])) (Nat.cast_nonneg _)
  · have h₂ : Tendsto (fun i => R i*S i/(D.K i : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hSqr
      · filter_upwards [hSR] with i hi
        exact div_nonneg (mul_nonneg (zero_le_one.trans (hi.1.trans hi.2)) (zero_le_one.trans hi.1))
          (Nat.cast_nonneg _)
      · filter_upwards [hSR] with i hi
        have hHi : R i*S i ≤ R i^2 := by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_left hi.2 (zero_le_one.trans (hi.1.trans hi.2))
        exact div_le_div_of_nonneg_right hHi (Nat.cast_nonneg _)
    simpa only [add_zero] using h₂.add hSqr

end WindowRanks
