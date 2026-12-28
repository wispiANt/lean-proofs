module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic
public import Joined.RoundingFourier

@[expose] public section

open Filter Finset
open scoped Topology BigOperators

namespace WindowRanks

theorem contraction_truncation (x L : ℝ) (hx : 0 ≤ x) (hL : 0 < L) :
    x ≤ (1+L)*(1-Real.exp (-x))+x^2/L := by
  have hExp : 1+x ≤ Real.exp x := by linarith only [Real.add_one_le_exp x]
  have hD : 0 ≤ 1-Real.exp (-x) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))
  by_cases h : x ≤ L
  · have hInv : Real.exp (-x) ≤ 1/(1+x) := by
      rw [Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by positivity) hExp
    have hh : x ≤ (1+x)*(1-Real.exp (-x)) := by
      have H := (le_div_iff₀ (show 0 < 1+x by positivity)).mp hInv
      nlinarith only [H]
    have H := mul_le_mul_of_nonneg_right (show 1+x ≤ 1+L by linarith only [h]) hD
    exact hh.trans (H.trans (le_add_of_nonneg_right (show 0 ≤ x^2/L by positivity)))
  · have hSq : x ≤ x^2/L := (le_div_iff₀ hL).mpr
      (by nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) hx])
    exact hSq.trans (le_add_of_nonneg_left (by positivity))

theorem expected_contraction_truncation {Ω : Type*} [Fintype Ω]
    (w f : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, 0 ≤ f x)
    (L : ℝ) (hL : 0 < L) :
    ∑ x, w x*f x ≤ (1+L)*(∑ x, w x*(1-Real.exp (-f x))) +
      (∑ x, w x*(f x)^2)/L := by
  rw [mul_sum,sum_div,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have H := mul_le_mul_of_nonneg_left (contraction_truncation (f x) L (hf x) hL) (hw x)
  convert H using 1 <;> ring

/-- The quadratic moment keeps the active matching mass uniformly
integrable when the expected exponential contraction vanishes. -/
theorem contraction_mean_tends_zero {Ω : ℕ → Type*} [∀ i, Fintype (Ω i)]
    (w f : (i : ℕ) → Ω i → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hf : ∀ i x, 0 ≤ f i x)
    (C : ℝ) (hC : 0 ≤ C)
    (hMoment : ∀ᶠ i in atTop, ∑ x, w i x*(f i x)^2 ≤ C)
    (hExp : Tendsto (fun i => ∑ x, w i x*(1-Real.exp (-f i x))) atTop (𝓝 0)) :
    Tendsto (fun i => ∑ x, w i x*f i x) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro p hp
    exact Eventually.of_forall fun i => hp.trans_le (sum_nonneg fun x _ => mul_nonneg (hw i x) (hf i x))
  · intro p hp
    let L := 1+2*C/p
    have hL : 0 < L := by dsimp [L]; positivity
    have hL' : C/L ≤ p/2 := (div_le_iff₀ hL).mpr (by
      dsimp [L]
      field_simp
      nlinarith only [hp,hC])
    have hp' : 0 < p/(2*(1+L)) := by positivity
    filter_upwards [hMoment,(tendsto_order.mp hExp).2 _ hp'] with i hM hE
    have H := expected_contraction_truncation (w i) (f i) (hw i) (hf i) L hL
    have H' := div_le_div_of_nonneg_right hM hL.le
    have H'' := (lt_div_iff₀ (show 0 < 2*(1+L) by positivity)).mp hE
    linarith only [H,H',hL',H'']

end WindowRanks
