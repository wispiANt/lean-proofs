module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic

@[expose] public section

namespace Location

open Filter
open scoped Topology

/-- The small mixture in §19.9(2) gives vanishing total end gain.
Choosing the smaller of the total gain and the square root of the
error scale avoids an explicit subsequence. -/
theorem end_gain_tendsto_of_mixtures (Y b : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C) (hY : ∀ᶠ i in atTop, 0 ≤ Y i)
    (hb₀ : ∀ᶠ i in atTop, 0 < b i) (hb : Tendsto b atTop (𝓝 0))
    (hMix : ∀ y : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ y i ∧ y i ≤ Y i) →
      Tendsto y atTop (𝓝 0) → ∀ᶠ i in atTop,
        y i ≤ C*(b i+(y i)^(3/2 : ℝ))) : Tendsto Y atTop (𝓝 0) := by
  let y (i : ℕ) := min (Y i) (√(b i))
  have hy : ∀ᶠ i in atTop, 0 ≤ y i ∧ y i ≤ Y i := hY.mono fun i h =>
    ⟨le_min h (Real.sqrt_nonneg _),min_le_left _ _⟩
  have hroot : Tendsto (fun i => √(b i)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hb.sqrt
  have hyT : Tendsto y atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hroot
      (hy.mono fun _ h => h.1) (.of_forall fun _ => min_le_right _ _)
  have hMix' := hMix y hy hyT
  have hsmall : Tendsto (fun i => C*(√(b i)+(√(b i))^(1/2 : ℝ))) atTop (𝓝 0) := by
    have h := hroot.sqrt
    simpa only [← Real.sqrt_eq_rpow,Real.sqrt_zero,add_zero,mul_zero] using (hroot.add h).const_mul C
  have hBound : ∀ᶠ i in atTop, Y i ≤ √(b i) := by
    filter_upwards [hb₀,hMix',hsmall.eventually_lt_const zero_lt_one] with i hi hM hS
    by_contra! hYi
    have hr : 0 < √(b i) := Real.sqrt_pos.mpr hi
    have he : y i = √(b i) := min_eq_right hYi.le
    rw [he, show (3/2:ℝ) = 1+1/2 by norm_num, Real.rpow_add hr, Real.rpow_one] at hM
    have hR : b i = (√(b i))^2 := (Real.sq_sqrt hi.le).symm
    conv at hM => rhs; arg 2; lhs; rw [hR]
    have hh : (√(b i))^2 + √(b i)*(√(b i))^(1/2:ℝ) =
        √(b i)*(√(b i)+(√(b i))^(1/2:ℝ)) := by ring
    rw [hh,mul_left_comm] at hM
    apply (not_le_of_gt hS)
    apply le_of_mul_le_mul_left _ hr
    simpa only [mul_one] using hM
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hroot hY hBound

/-- The cubic payment and benchmark reduce the clipping scale to the
benchmark scale once the first-order end payment has a uniform surplus. -/
theorem end_scale_of_payments (Y z B U L : ℕ → ℝ) (c C : ℝ)
    (hc : 0 < c) (hC : 0 ≤ C) (hB : ∀ᶠ i in atTop, 0 ≤ Y i ∧ 0 ≤ z i ∧ B i = Y i+z i)
    (hu : ∀ᶠ i in atTop, U i ≤ C*z i)
    (hpay : ∀ᶠ i in atTop, c*B i ≤ U i+L i)
    (herr : ∀ e > 0, ∀ᶠ i in atTop, L i ≤ e*B i) :
    ∀ᶠ i in atTop, B i ≤ (2*C/c)*z i := by
  filter_upwards [hB, hu, hpay, herr (c/2) (by positivity)] with i hi hui hpayi herri
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith only [hui,hpayi,herri]

end Location
