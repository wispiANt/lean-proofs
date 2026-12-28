module

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Joined.WindowMerge.MeasureDisplacement

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace WindowMerge

/-- Measurable shell envelopes may bound the error almost surely.
This form allows random reads of right limits at interior jump times. -/
theorem gaussian_read_from_power_envelopes {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (n : ℕ) (Θ F : Ω → ℝ) (S : Fin (n+1) → Ω → ℝ≥0∞)
    (hΘm : Measurable Θ) (hΘ : ∀ x, |Θ x| ≤ n)
    (hSm : ∀ i, Measurable (S i)) (hSfin : ∀ i x, S i x ≠ ⊤)
    (hpoint : ∀ᵐ x ∂μ, ∀ i : Fin (n+1), |Θ x| ≤ i.val → ENNReal.ofReal (|F x|^8) ≤ S i x)
    (C E c τ : ℝ) (hC : 0 ≤ C) (hE : 0 ≤ E) (hc : 0 < c) (hτ : 0 ≤ τ)
    (hP : ∀ u ≥ 0, μ {x | u ≤ |Θ x|} ≤ ENNReal.ofReal (C*Real.exp (-c*u^2)))
    (hM : ∀ i, (∫⁻ x, S i x ∂μ) ≤ ENNReal.ofReal (E*τ^4*(1+(i.val:ℝ))^12)) :
    (∫⁻ x, ENNReal.ofReal (|F x|^4) ∂μ) ≤
      ENNReal.ofReal (Real.sqrt (C*Real.exp c*E)*τ^2 *
        (720*(2/c)^6*Real.exp (2*c)/(1-Real.exp (-c/2)))) := by
  classical
  let A (i : Fin (n+1)) (x : Ω) := (S i x).toReal^(1/8:ℝ)
  let Good (x : Ω) := ∀ i : Fin (n+1), |Θ x| ≤ i.val → ENNReal.ofReal (|F x|^8) ≤ S i x
  let D (x : Ω) (_ : ℝ) := if Good x then F x else 0
  have hAm (i : Fin (n+1)) : Measurable (A i) := (hSm i).ennreal_toReal.pow_const _
  have hA8 (i : Fin (n+1)) (x : Ω) : (A i x)^8 = (S i x).toReal := by
    dsimp only [A]
    rw [← Real.rpow_natCast,← Real.rpow_mul ENNReal.toReal_nonneg,
      show ((1/8:ℝ)*(8:ℕ))=1 by norm_num,Real.rpow_one]
  have hbound (i : Fin (n+1)) (x : Ω) (hx : |Θ x| ≤ i.val) : |D x (Θ x)| ≤ A i x := by
    by_cases hg : Good x
    · have hh := ENNReal.toReal_mono (hSfin i x) (hg i hx)
      rw [ENNReal.toReal_ofReal (by positivity),← hA8] at hh
      dsimp only [D]
      rw [ite_eq_left hg]
      exact le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (Real.rpow_nonneg ENNReal.toReal_nonneg _) hh
    · dsimp only [D]
      rw [ite_eq_right hg,abs_zero]
      exact Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hb (i : Fin (n+1)) :
      (∫⁻ x, ENNReal.ofReal ((A i x)^8) ∂μ) ≤ ENNReal.ofReal (E*τ^4*(1+(i.val:ℝ))^12) := by
    simp only [hA8,ENNReal.ofReal_toReal (hSfin _ _)]
    exact hM i
  have he : (∫⁻ x, ENNReal.ofReal (|F x|^4) ∂μ) = ∫⁻ x, ENNReal.ofReal (|D x (Θ x)|^4) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hpoint] with x hx
    simp only [D,ite_eq_left (show Good x from hx)]
  rw [he]
  exact measurable_gaussian_displacement_fourth μ n Θ D A hΘm hAm hΘ hbound
    C E c τ hC hE hc hτ hP hb

end WindowMerge
