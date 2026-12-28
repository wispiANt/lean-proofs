module

public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Joined.Components

@[expose] public section

/-! The positive overlap argument for two good score groups (§4.1, Step 4(e)). -/

open Set MeasureTheory
open scoped Pointwise

namespace Diffuse

set_option maxHeartbeats 650000

/-- The two restricted group densities have positive overlap if the
unrestricted overlap exceeds the probability lost in either group,
weighted by the other group's density bound. -/
theorem price_positive_overlap {n : ℕ} (f₁ f₂ g₁ g₂ : Vec n → ℝ)
    (C₁ C₂ : Set (Vec n)) (M₁ M₂ : ℝ) (_hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf₁ : Integrable f₁) (hf₂ : Integrable f₂) (hg₁ : Integrable g₁) (hg₂ : Integrable g₂)
    (h₁ : ∀ x, 0 ≤ g₁ x ∧ g₁ x ≤ f₁ x ∧ f₁ x ≤ M₁)
    (h₂ : ∀ x, 0 ≤ g₂ x ∧ g₂ x ≤ f₂ x ∧ f₂ x ≤ M₂)
    (hC₁ : ∀ x, 0 < g₁ x → x ∈ C₁) (hC₂ : ∀ x, 0 < g₂ x → x ∈ C₂)
    (hgap : M₂ * (∫ x, f₁ x - g₁ x) + M₁ * (∫ x, f₂ x - g₂ x) <
      ∫ x, f₁ x * f₂ (-x)) :
    ∃ x ∈ C₁, -x ∈ C₂ := by
  have hneg : MeasurePreserving (fun x : Vec n => -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hcompf : Integrable (fun x => f₂ (-x)) :=
    (hneg.integrable_comp hf₂.aestronglyMeasurable).mpr hf₂
  have hcompg : Integrable (fun x => g₂ (-x)) :=
    (hneg.integrable_comp hg₂.aestronglyMeasurable).mpr hg₂
  have hfprod : Integrable (fun x => f₁ x * f₂ (-x)) := by
    refine (hf₁.const_mul M₂).mono (hf₁.aestronglyMeasurable.mul hcompf.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    have h₁' := h₁ x
    have h₂' := h₂ (-x)
    rw [Real.norm_of_nonneg (mul_nonneg (h₁'.1.trans h₁'.2.1) (h₂'.1.trans h₂'.2.1)),
      Real.norm_of_nonneg (mul_nonneg hM₂ (h₁'.1.trans h₁'.2.1))]
    nlinarith [mul_le_mul_of_nonneg_left h₂'.2.2 (h₁'.1.trans h₁'.2.1)]
  have hgprod : Integrable (fun x => g₁ x * g₂ (-x)) := by
    refine hfprod.mono (hg₁.aestronglyMeasurable.mul hcompg.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    have h₁' := h₁ x
    have h₂' := h₂ (-x)
    rw [Real.norm_of_nonneg (mul_nonneg h₁'.1 h₂'.1),
      Real.norm_of_nonneg (mul_nonneg (h₁'.1.trans h₁'.2.1) (h₂'.1.trans h₂'.2.1))]
    exact mul_le_mul h₁'.2.1 h₂'.2.1 h₂'.1 (h₁'.1.trans h₁'.2.1)
  have hdom (x : Vec n) :
      f₁ x * f₂ (-x) - g₁ x * g₂ (-x) ≤
        M₂*(f₁ x-g₁ x) + M₁*(f₂ (-x)-g₂ (-x)) := by
    have ha := mul_le_mul_of_nonneg_left (h₂ (-x)).2.2 (sub_nonneg.mpr (h₁ x).2.1)
    have hb := mul_le_mul_of_nonneg_right ((h₁ x).2.1.trans (h₁ x).2.2)
      (sub_nonneg.mpr (h₂ (-x)).2.1)
    nlinarith
  have h₀ := integral_mono (hfprod.sub hgprod)
    (((hf₁.sub hg₁).const_mul M₂).add ((hcompf.sub hcompg).const_mul M₁)) hdom
  have hl := integral_sub hfprod hgprod
  have hr := integral_add ((hf₁.sub hg₁).const_mul M₂) ((hcompf.sub hcompg).const_mul M₁)
  simp only [Pi.sub_apply, Pi.add_apply] at h₀ hl hr
  rw [hl, hr, integral_const_mul, integral_const_mul] at h₀
  have hI := h₀
  have hflip : (∫ x, f₂ (-x)-g₂ (-x)) = ∫ x, f₂ x-g₂ x :=
    hneg.integral_comp (Homeomorph.neg (Vec n)).measurableEmbedding (f₂-g₂)
  rw [hflip] at hI
  have hgpos : 0 < ∫ x, g₁ x*g₂ (-x) := by linarith
  have hsome : ∃ x, 0 < g₁ x*g₂ (-x) := by
    by_contra! h
    exact not_lt_of_ge (integral_nonpos h) hgpos
  obtain ⟨x,hx⟩ := hsome
  exact ⟨x,hC₁ x (pos_of_mul_pos_left hx (h₂ (-x)).1),
    hC₂ (-x) (pos_of_mul_pos_right hx (h₁ x).1)⟩

end Diffuse
