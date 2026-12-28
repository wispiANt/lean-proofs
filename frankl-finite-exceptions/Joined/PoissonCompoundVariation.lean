module

public import Joined.PoissonCompound
public import Joined.PoissonRemoval

@[expose] public section

/-! Uniform first-order expansion of finite-intensity Poisson sums
with arbitrary bounded measurable tests. -/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal

noncomputable section

namespace Diffuse

private theorem poisson_compound_integral (r : ℝ≥0) (Q : ProbabilityMeasure ℝ)
    (f : ℝ → ℝ) (hf : Measurable f) (hB : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    (∫ x, f x ∂(poissonCompound r Q : Measure ℝ)) =
      ∫ n, (∫ w : ℕ → ℝ, f (poissonMarkSum (n,w))
        ∂Measure.infinitePi (fun _ : ℕ => (Q : Measure ℝ))) ∂poissonMeasure r := by
  let μ := (poissonMeasure r).prod (Measure.infinitePi (fun _ : ℕ => (Q : Measure ℝ)))
  have hm : Measurable poissonMarkSum := by
    apply measurable_from_prod_countable_right
    intro n
    change Measurable (fun w : ℕ → ℝ => ∑ i : Fin n, w i.val)
    exact Finset.measurable_sum _ fun (i : Fin n) _ => measurable_pi_apply i.val
  change (∫ x, f x ∂μ.map poissonMarkSum) = _
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable,integral_prod]
  apply (integrable_const (1:ℝ)).mono' (hf.comp hm).aestronglyMeasurable
  exact ae_of_all _ fun p => by
    change ‖f (poissonMarkSum p)‖ ≤ 1
    rw [Real.norm_of_nonneg (hB _).1]
    exact (hB _).2

theorem poisson_compound_first_variation (r : ℝ≥0) (hr : (r:ℝ) ≤ 1)
    (Q : ProbabilityMeasure ℝ) (f : ℝ → ℝ) (hf : Measurable f)
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |(∫ x, f x ∂(poissonCompound r Q : Measure ℝ))-f 0-
      (r:ℝ)*((∫ w, f w ∂(Q : Measure ℝ))-f 0)| ≤ 3*(r:ℝ)^2 := by
  let I := Measure.infinitePi (fun _ : ℕ => (Q : Measure ℝ))
  let g (n : ℕ) := ∫ w : ℕ → ℝ, f (poissonMarkSum (n,w)) ∂I
  have hm (n : ℕ) : Measurable (fun w : ℕ → ℝ => f (poissonMarkSum (n,w))) := by
    apply hf.comp
    change Measurable (fun w : ℕ → ℝ => ∑ i : Fin n, w i.val)
    exact Finset.measurable_sum _ fun (i : Fin n) _ => measurable_pi_apply i.val
  have hg (n : ℕ) : 0 ≤ g n ∧ g n ≤ 1 := by
    refine ⟨integral_nonneg (fun w => (hB _).1),?_⟩
    have hi : Integrable (fun w : ℕ → ℝ => f (poissonMarkSum (n,w))) I := by
      apply (integrable_const (1:ℝ)).mono' (hm n).aestronglyMeasurable
      exact ae_of_all _ fun w => by rw [Real.norm_of_nonneg (hB _).1]; exact (hB _).2
    exact (integral_mono hi (integrable_const 1) fun w => (hB _).2).trans_eq (by simp)
  have h₀ : g 0 = f 0 := by simp [g,poissonMarkSum,I]
  have h₁ : g 1 = ∫ w, f w ∂(Q : Measure ℝ) := by
    have he : (fun w : ℕ → ℝ => f (poissonMarkSum (1,w))) = fun w => f (w 0) := by
      funext w
      simp [poissonMarkSum,Fin.sum_univ_one]
    have hm : (I.map (fun w => w 0)) = (Q : Measure ℝ) :=
      Measure.infinitePi_map_eval _ _
    dsimp only [g]
    rw [he,← integral_map (measurable_pi_apply 0).aemeasurable hf.aestronglyMeasurable,hm]
  have h := poisson_one_jump_linear_error r hr g hg
  rw [h₀,h₁] at h
  rwa [poisson_compound_integral r Q f hf hB]

end Diffuse
