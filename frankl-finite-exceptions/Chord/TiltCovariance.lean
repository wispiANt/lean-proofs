module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Ordered-pair covariance and the cutoff crossing in the tilt proof. -/

open MeasureTheory

namespace Chord

theorem integral_ordered_pair_covariance (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f g : ℝ → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hyf : Integrable (fun y => y*f y) μ) (hyg : Integrable (fun y => y*g y) μ) :
    (∫ y, y*f y ∂μ) * (∫ y, g y ∂μ) - (∫ y, f y ∂μ) * (∫ y, y*g y ∂μ) =
      ∫ p in {p : ℝ × ℝ | p.2 < p.1},
        (p.1-p.2)*(f p.1*g p.2 - g p.1*f p.2) ∂μ.prod μ := by
  let P := μ.prod μ
  let A := {p : ℝ × ℝ | p.2 < p.1}
  let H (p : ℝ × ℝ) := (p.1-p.2)*f p.1*g p.2
  let K (p : ℝ × ℝ) := (p.1-p.2)*(f p.1*g p.2 - g p.1*f p.2)
  have hA : MeasurableSet A := measurableSet_lt measurable_snd measurable_fst
  have hH₁ : Integrable (fun p : ℝ × ℝ => (p.1*f p.1)*g p.2) P := hyf.mul_prod hg
  have hH₂ : Integrable (fun p : ℝ × ℝ => f p.1*(p.2*g p.2)) P := hf.mul_prod hyg
  have hH : Integrable H P := by
    convert hH₁.sub hH₂ using 1
    ext p
    dsimp [H]
    ring
  have h1 : (∫ p, H p ∂P) = (∫ y, y*f y ∂μ) * (∫ y, g y ∂μ) -
      (∫ y, f y ∂μ) * (∫ y, y*g y ∂μ) := by
    have he : H = fun p : ℝ × ℝ => (p.1*f p.1)*g p.2 - f p.1*(p.2*g p.2) := by
      funext p
      dsimp [H]
      ring
    rw [he, integral_sub hH₁ hH₂]
    exact congrArg₂ (· - ·)
      (integral_prod_mul (μ := μ) (ν := μ) (fun y => y*f y) g)
      (integral_prod_mul (μ := μ) (ν := μ) f (fun y => y*g y))
  have hsplit : (∫ p, H p ∂P) = (∫ p in A, H p ∂P) +
      (∫ p in A, H p.swap ∂P) := by
    rw [← integral_add_compl hA hH]
    congr 1
    rw [← integral_indicator hA.compl, ← integral_indicator hA]
    rw [← integral_prod_swap (μ := μ) (ν := μ) (A.indicator (fun p => H p.swap))]
    apply integral_congr_ae
    apply ae_of_all
    intro p
    by_cases h₁ : p.2 < p.1
    · have h₂ : ¬ p.1 < p.2 := not_lt_of_ge h₁.le
      simp [A, h₁, h₂]
    · by_cases h₂ : p.1 < p.2
      · simp [A, h₁, h₂]
      · have he : p.1 = p.2 := le_antisymm (le_of_not_gt h₁) (le_of_not_gt h₂)
        simp [A, H, he]
  calc
    _ = (∫ p, H p ∂P) := h1.symm
    _ = _ := by
      rw [hsplit]
      change (∫ p in A, H p ∂P) + (∫ p in A, (H ∘ Prod.swap) p ∂P) =
        ∫ p in A, K p ∂P
      rw [← integral_add hH.integrableOn hH.swap.integrableOn]
      apply integral_congr_ae
      apply ae_of_all
      intro p
      change H p + H p.swap = K p
      dsimp [H, K]
      ring

theorem integral_tilted_cutoff_difference {ρ : Measure ℝ} {s q u v : ℝ}
    (h : v < u) (hi : Integrable (fun t => Real.exp (s*t)) ρ) :
    (∫ t in Set.Iic (q-v), Real.exp (s*t) ∂ρ) -
      (∫ t in Set.Iic (q-u), Real.exp (s*t) ∂ρ) =
      ∫ t in Set.Ioc (q-u) (q-v), Real.exp (s*t) ∂ρ := by
  have hsub : Set.Iic (q-u) ⊆ Set.Iic (q-v) := Set.Iic_subset_Iic.mpr (by linarith)
  rw [← setIntegral_sdiff measurableSet_Iic hi.integrableOn hsub, Set.Iic_sdiff_Iic]

end Chord
