module

public import Joined.FiniteEnergyIncrease
public import Joined.WideMergerEnergy

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem wide_energy_form {Ω : Type*} [Fintype Ω] (W : Ω → ℝ) (X Z : Ω → ℤ) (Y : ℤ → Ω → ℤ)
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
    let risk (U : Ω → ℤ) := finiteEnergy univ W (fun x => (U x:ℝ)) h c
    let mean (U : Ω → ℤ) := ∑ x, W x*(U x:ℝ)
    let G (x) := X x+Y (X x) x
    mean X + mean Z ≤ mean G + 130*completedMergerMeanError C h*(risk X+ risk Z) ∧
      risk G ≤ (13/10)*(risk X+risk Z) := by
  intro c risk mean G
  let v (U : Ω → ℤ) (p : ℝ) := ∑ x, W x*|(U x:ℝ)-mean U|^p
  have hv (U) (p) : 0 ≤ v U p := sum_nonneg fun x _ => mul_nonneg (hw x) (by positivity)
  have he (U) : risk U = v U 2 + c*((v U h)^(1/h))^2 := by
    change ((v U (↑(2:ℕ):ℝ))^(1/(↑(2:ℕ):ℝ)))^2 + c*((v U h)^(1/h))^2 = _
    push_cast
    rw [← Real.rpow_two ((v U 2)^(1/(2:ℝ))),← Real.rpow_mul (hv U 2)]
    norm_num
  obtain ⟨hm,hr⟩ := wide_merger_energy W X Z Y l₁ u₁ l₂ u₂ C hC hw hn hl₁ hl₂ hX hZ hY
    href h R hRa hRb hh hhp hsmall
  rw [he X,he Z]
  refine ⟨hm.trans (add_le_add le_rfl ?_),?_⟩
  · let s := (v X h)^(1/h)
    let t := (v Z h)^(1/h)
    have hD : 0 ≤ completedMergerMeanError C h := by unfold completedMergerMeanError; positivity
    change completedMergerMeanError C h*s*t ≤ 130*completedMergerMeanError C h*
      (v X 2+c*s^2+(v Z 2+c*t^2))
    unfold c
    linear_combination completedMergerMeanError C h/2*sq_nonneg (s-t) +
      130*completedMergerMeanError C h*(hv X 2) + 130*completedMergerMeanError C h*(hv Z 2)
  · unfold risk finiteEnergy
    push_cast
    exact hr

end Window.Pairs
