module

public import Joined.WideCenteredMerger

@[expose] public section

open WindowRanks WindowTree WindowMerge
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem wide_merger_energy {Ω : Type*} [Fintype Ω] (W : Ω → ℝ) (X Z : Ω → ℤ) (Y : ℤ → Ω → ℤ)
    (l₁ u₁ l₂ u₂ : ℤ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ x, 0 ≤ W x) (hn : ∑ x, W x = 1)
    (hl₁ : l₁ ≤ u₁) (hl₂ : l₂ ≤ u₂)
    (hX : ∀ x, l₁ ≤ X x ∧ X x ≤ u₁) (hZ : ∀ x, l₂ ≤ Z x ∧ Z x ≤ u₂)
    (hY : ∀ i x, l₂ ≤ Y i x ∧ Y i x ≤ u₂)
    (href : WideReference W X Z Y l₁ u₁ l₂ u₂ C) (h R : ℝ)
    (hRa : 2+(u₁ : ℝ)-l₁ ≤ R) (hRb : 2+(u₂ : ℝ)-l₂ ≤ R)
    (hh : 2 < h) (hhp : h < 256/127)
    (hsmall : completedMergerPowerError C R h ≤ 1/100 ∧
      completedMergerPowerError C R 2 ≤ 1/10 ∧ completedMergerMeanError C h*R ≤ 1/100) :
    let c : ℝ := 1/260
    let S := (univ : Finset Ω)
    let μ := ∑ x, W x*(X x : ℝ)
    let ν := ∑ x, W x*(Z x : ℝ)
    let v₁ (p : ℝ) := ∑ x, W x*|(X x : ℝ)-μ|^p
    let v₂ (p : ℝ) := ∑ x, W x*|(Z x : ℝ)-ν|^p
    let g (x : Ω) := ((X x+Y (X x) x : ℤ) : ℝ)
    let s := (v₁ h)^(1/h : ℝ)
    let t := (v₂ h)^(1/h : ℝ)
    μ+ν ≤ (∑ x ∈ S, W x*g x)+
      completedMergerMeanError C h*s*t ∧
    (centeredPowerNorm S W 2 g)^2+c*(centeredPowerNorm S W h g)^2 ≤
      (13/10)*((v₁ 2+c*s^2)+(v₂ 2+c*t^2)) := by
  intro c S μ ν v₁ v₂ g s t
  obtain ⟨hm,hv,hhigher⟩ := wide_centered_merger W X Z Y l₁ u₁ l₂ u₂ C hC hw hn hl₁ hl₂ hX hZ hY href h R (1/100) hRa hRb hh hhp (by norm_num)
  refine ⟨?_,?_⟩
  · have h := (abs_le.mp hm).1
    change -(completedMergerMeanError C _*s*t) ≤
      (∑ x ∈ S, W x*g x)-(μ+ν) at h
    linarith only [h]
  let V := v₁ 2+v₂ 2
  let H := s^2+t^2
  have h₁ (p : ℝ) : 0 ≤ v₁ p := sum_nonneg fun x _ => mul_nonneg (hw x) (Real.rpow_nonneg (abs_nonneg _) _)
  have h₂ (p : ℝ) : 0 ≤ v₂ p := sum_nonneg fun x _ => mul_nonneg (hw x) (Real.rpow_nonneg (abs_nonneg _) _)
  have hV : 0 ≤ V := add_nonneg (h₁ 2) (h₂ 2)
  have hH : 0 ≤ H := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hp (x : ℝ) (hx : 0 ≤ x) : (x^(1/h : ℝ))^2 = x^(2/h : ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hx]
    congr 1
    push_cast
    ring
  have hH' : H = (v₁ h)^(2/h : ℝ)+(v₂ h)^(2/h : ℝ) := by
    dsimp only [H,s,t]
    rw [hp _ (h₁ h),hp _ (h₂ h)]
  have hv' : (centeredPowerNorm S W 2 g)^2 ≤ (11/10)*V := by
    change _ ≤ (1+completedMergerPowerError C R 2)*V at hv
    exact hv.trans (mul_le_mul_of_nonneg_right (by linarith only [hsmall.2.1]) hV)
  have hh' := hhigher hsmall.2.2
  change (centeredPowerNorm S W h g)^2 ≤
    (1+1/100)*(1+completedMergerPowerError C R h+1/100)*
    ((v₁ h)^(2/h : ℝ)+(v₂ h)^(2/h : ℝ))+
    (1+1/100)*24^(2/h : ℝ)*V at hh'
  rw [← hH'] at hh'
  have h24 : (24 : ℝ)^(2/h : ℝ) ≤ 24 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one (by linarith : 0 < h)).mpr hh.le)).trans_eq
      (Real.rpow_one _)
  have hh'' : (centeredPowerNorm S W h g)^2 ≤ (11/10)*H+25*V :=
    hh'.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hsmall.1]) hH)
      (mul_le_mul_of_nonneg_right (by linarith only [h24]) hV))
  have hRisk : (v₁ 2+c*s^2)+(v₂ 2+c*t^2) = V+c*H := by
    change v₁ 2+c*s^2+(v₂ 2+c*t^2) =
      v₁ 2+v₂ 2+c*(s^2+t^2)
    ring
  rw [hRisk]
  dsimp only [c]
  linarith only [hv',hh'',hV,hH]

end Window.Pairs
