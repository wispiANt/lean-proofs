module

public import Joined.TrialAggregateMoments
public import Joined.TrialSampledComponent

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_aggregate_scale {α : Type*} [Fintype α] (c : α → ℝ) (k l : ℕ)
    (r ε P L S B : ℝ) (hr : 3 ≤ r) (hε₁ : ε ≤ 1/2)
    (h : TrialSampling c k l r ε P L S B) (s : ℤ) (hs : s = (k:ℤ)+l) :
    0 ≤ trialSliceVar s c ∧ trialSliceVar s c ≤ 6*S^2 := by
  obtain ⟨hkl,hD,_,hk,hl,hQ,_⟩ := h
  have hx := trialFront_size α (show 0 ≤ s by omega) (by omega)
  let n := (Fintype.card α : ℝ)
  let D := ((k+l : ℕ) : ℝ)
  have hr' : 0 < r := by linarith
  have hn : 2 ≤ n := by unfold n; exact_mod_cast hD.trans hkl
  have hn' : 0 < n := by linarith
  have hn₁ : 0 < n-1 := by linarith
  have hD' : 2 ≤ D := by unfold D; exact_mod_cast hD
  have hd : D ≤ n := by unfold D n; exact_mod_cast hkl
  have hfrac : D/n ≤ 3/r := by
    apply (div_le_iff₀ hn').mpr
    have hrows := add_le_add (abs_le.mp hk).2 (abs_le.mp hl).2
    have hεm := mul_le_mul_of_nonneg_right hε₁ (show 0 ≤ n / r by positivity)
    change (k:ℝ)-n/r+((l:ℝ)-n/r) ≤ ε*(n/r)+ε*(n/r) at hrows
    rw [show D = (k:ℝ)+l by simp [D]]
    linarith only [hrows,hεm,show 3/r*n = 3*(n/r) by ring]
  unfold trialSliceVar
  rw [show (trialFront α s).card=k+l by omega]
  let Q := ∑ x, c x ^ 2
  change 0 ≤ D*(n-D)/(n*(n-1))*Q ∧ D*(n-D)/(n*(n-1))*Q ≤ _
  have hq : 0 ≤ Q := by unfold Q; positivity
  have h₁ : 0 ≤ D := by linarith
  refine ⟨mul_nonneg (div_nonneg (mul_nonneg h₁ (sub_nonneg.mpr hd)) (by positivity)) hq,?_⟩
  have h₂ : (n-D)/(n-1) ≤ 2 := (div_le_iff₀ hn₁).mpr (by linarith)
  calc
    _ = D/n*((n-D)/(n-1))*Q := by field_simp
    _ ≤ 3/r*2*(r*S^2) := mul_le_mul
      (mul_le_mul hfrac h₂ (div_nonneg (sub_nonneg.mpr hd) hn₁.le) (by positivity)) hQ hq (by positivity)
    _ = _ := by field_simp; ring

end Window.Pairs
