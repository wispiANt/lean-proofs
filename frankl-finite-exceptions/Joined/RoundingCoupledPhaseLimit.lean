module

public import Joined.MatchingPhaseExperiment
public import Joined.RoundingPhaseLimit
public import Joined.RoundingStopComparison

@[expose] public section

open Finset Filter
open scoped Topology

namespace WindowRanks

open Classical in
/-- The integer cutoff change yields the phase limit from the five
finite-probability estimates and the linear increment's second
moment. No moment on the cutoff change itself is required. -/
theorem rounding_coupled_phase_limit {Ω : ℕ → Type*} [∀ i, Fintype (Ω i)]
    (w Z : (i : ℕ) → Ω i → ℝ)
    (T U : (i : ℕ) → Ω i → ℤ) (F G : (i : ℕ) → Ω i → ℤ → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hmass : ∀ i, ∑ x, w i x = 1)
    (B : ℝ) (hB : 0 ≤ B) (hMoment : ∀ᶠ i in atTop, ∑ x, w i x*(Z i x)^2 ≤ B)
    (hGood : ∀ η : ℝ, 0 < η → Tendsto (fun i =>
      ∑ x, if
        |(T i x : ℝ)-F i x (T i x)| ≤ η ∧
        |(U i x : ℝ)-G i x (U i x)| ≤ η ∧
        |F i x (T i x)-F i x (max (T i x) (U i x))| ≤ η*(1+|((U i x-T i x : ℤ) : ℝ)|) ∧
        |G i x (U i x)-G i x (max (T i x) (U i x))| ≤ η*(1+|((U i x-T i x : ℤ) : ℝ)|) ∧
        |G i x (max (T i x) (U i x))-F i x (max (T i x) (U i x))-Z i x| ≤ η
      then 0 else w i x) atTop (𝓝 0)) :
    Tendsto (fun i => ∑ x, (w i x : ℂ)*roundingPhase (Z i x)) atTop (𝓝 1) := by
  classical
  have hTight (ε : ℝ) (hε : 0 < ε) : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ i in atTop,
      (∑ x, if A < |Z i x| then w i x else 0) ≤ ε := by
    let A := 1+Real.sqrt (B/ε)
    have hA : 0 < A := zero_lt_one.trans_le (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    have hE : B ≤ ε*A^2 := by
      have H := Real.sq_sqrt (div_nonneg hB hε.le)
      have hs := Real.sqrt_nonneg (B/ε)
      have hV : B/ε ≤ A^2 := by unfold A; nlinarith only [H,hs]
      have hV' := (div_le_iff₀ hε).mp hV
      nlinarith only [hV']
    refine ⟨A,hA.le,?_⟩
    filter_upwards [hMoment] with i hi
    have hTail : (∑ x, if A < |Z i x| then w i x else 0)*A^2 ≤ B := by
      rw [sum_mul]
      refine (sum_le_sum fun x _ => ?_).trans hi
      split_ifs with hx
      · rw [← sq_abs (Z i x)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le hx.le 2) (hw i x)
      · exact (by simpa only [zero_mul] using mul_nonneg (hw i x) (sq_nonneg (Z i x)))
    exact le_of_mul_le_mul_right (hTail.trans hE) (sq_pos_of_pos hA)
  have hRelative := rounding_stop_relative_limit w Z T U F G hw hGood
  have hAbsolute := rounding_absolute_error_of_relative w Z
    (fun i x => ((U i x-T i x : ℤ) : ℝ)) hw hTight hRelative
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have H := phase_limit_of_integer_approximation w Z (fun i x => U i x-T i x) hw hmass
    (fun δ hδ => by simpa only [abs_sub_comm] using hAbsolute δ hδ)
  simpa only [roundingPhase,Nat.cast_ofNat] using H

end WindowRanks
