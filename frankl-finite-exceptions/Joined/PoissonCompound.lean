module

public import Mathlib.Probability.Independence.InfinitePi
public import Joined.PoissonGridLaw

@[expose] public section

/-! A finite-intensity compound Poisson law with arbitrary marks. -/

open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal ProbabilityTheory

noncomputable section

namespace Diffuse

def poissonMarkSum (p : ℕ × (ℕ → ℝ)) : ℝ := ∑ i : Fin p.1, p.2 i.val

theorem measurable_poissonMarkSum : Measurable poissonMarkSum := by
  apply measurable_from_prod_countable_right
  intro n
  change Measurable (fun w : ℕ → ℝ => ∑ i : Fin n, w i.val)
  exact Finset.measurable_sum _ fun (i : Fin n) _ => measurable_pi_apply i.val

def poissonCompound (r : ℝ≥0) (ν : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ⟨((poissonMeasure r).prod (Measure.infinitePi (fun _ : ℕ => (ν : Measure ℝ)))).map poissonMarkSum,
    (Measure.isProbabilityMeasure_map_iff measurable_poissonMarkSum.aemeasurable).mpr inferInstance⟩

private theorem poisson_first_coordinates (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    MeasurePreserving (fun (w : ℕ → ℝ) (i : Fin n) => w i.val)
      (Measure.infinitePi (fun _ : ℕ => ν)) (Measure.pi (fun _ : Fin n => ν)) := by
  refine ⟨Measurable.of_eval (fun (i : Fin n) => measurable_pi_apply i.val),?_⟩
  rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,Measure.infinitePi_eq_pi]

set_option maxHeartbeats 1200000 in
private theorem poisson_fixed_mark_mgf (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ)
    (hν : Integrable (fun w : ℝ => Real.exp (t*w)) ν) (n : ℕ) :
    Integrable (fun w : ℕ → ℝ => Real.exp (t*poissonMarkSum (n,w)))
      (Measure.infinitePi (fun _ : ℕ => ν)) ∧
    (∫ w : ℕ → ℝ, Real.exp (t*poissonMarkSum (n,w)) ∂Measure.infinitePi (fun _ : ℕ => ν)) =
      (mgf id ν t)^n := by
  let g (x : Fin n → ℝ) := ∏ i : Fin n, Real.exp (t*x i)
  let f (w : ℕ → ℝ) (i : Fin n) := w i.val
  let I := Measure.infinitePi (fun _ : ℕ => ν)
  let P := Measure.pi (fun _ : Fin n => ν)
  have hp : MeasurePreserving f I P := poisson_first_coordinates ν n
  have hi : Integrable g P :=
    Integrable.fin_nat_prod (μ := fun _ : Fin n => ν) (f := fun (_ : Fin n) x => Real.exp (t*x))
      (fun _ => hν)
  have hg : Integrable g (I.map f) := hp.map_eq ▸ hi
  have he : (fun w : ℕ → ℝ => Real.exp (t*poissonMarkSum (n,w))) = g ∘ f := by
    funext w
    change Real.exp (t*(∑ i : Fin n,w i.val)) = ∏ i : Fin n, Real.exp (t*w i.val)
    rw [mul_sum,Real.exp_sum]
  rw [he]
  refine ⟨(integrable_map_measure hg.aestronglyMeasurable hp.measurable.aemeasurable).mp hg,?_⟩
  change (∫ w, g (f w) ∂I) = (mgf id ν t)^n
  rw [← integral_map hp.measurable.aemeasurable hg.aestronglyMeasurable,hp.map_eq]
  simpa only [g,P,mgf,id_eq,Fintype.card_fin] using
    (integral_fintype_prod_eq_pow (ι := Fin n) (μ := ν) (fun x => Real.exp (t*x)))

theorem poissonCompound_mgf (r : ℝ≥0) (ν : ProbabilityMeasure ℝ) (t : ℝ)
    (hν : Integrable (fun w : ℝ => Real.exp (t*w)) (ν : Measure ℝ)) :
    Integrable (fun x : ℝ => Real.exp (t*x)) (poissonCompound r ν : Measure ℝ) ∧
      mgf id (poissonCompound r ν : Measure ℝ) t =
        Real.exp ((r : ℝ)*(mgf id (ν : Measure ℝ) t-1)) := by
  let m := mgf id (ν : Measure ℝ) t
  have hm : 0 ≤ m := integral_nonneg fun _ => Real.exp_nonneg _
  have hpow : Integrable (fun n : ℕ => m^n) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    simp only [norm_pow,Real.norm_of_nonneg hm]
    have h (n : ℕ) : Real.exp (-(r : ℝ)) * (r : ℝ)^n / n.factorial * m^n =
        Real.exp (-(r : ℝ)) * (((r : ℝ)*m)^n/n.factorial) := by rw [mul_pow]; ring
    simp_rw [h]
    exact (NormedSpace.expSeries_div_hasSum_exp ((r:ℝ)*m)).summable.mul_left _
  let g (p : ℕ × (ℕ → ℝ)) := Real.exp (t*poissonMarkSum p)
  have hg : Measurable g := Real.continuous_exp.measurable.comp (measurable_poissonMarkSum.const_mul t)
  have hi : Integrable g ((poissonMeasure r).prod (Measure.infinitePi (fun _ : ℕ => (ν : Measure ℝ)))) := by
    apply (integrable_prod_iff hg.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun n => (poisson_fixed_mark_mgf (ν : Measure ℝ) t hν n).1,?_⟩
    have he (n : ℕ) : (∫ w : ℕ → ℝ, ‖g (n,w)‖ ∂Measure.infinitePi (fun _ : ℕ => (ν : Measure ℝ))) =
        m^n := by
      simp only [g,Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact (poisson_fixed_mark_mgf (ν : Measure ℝ) t hν n).2
    simpa only [he] using hpow
  refine ⟨(integrable_map_measure (by fun_prop) measurable_poissonMarkSum.aemeasurable).mpr hi,?_⟩
  change (∫ x : ℝ, Real.exp (t*x) ∂Measure.map poissonMarkSum _) = _
  rw [integral_map measurable_poissonMarkSum.aemeasurable (by fun_prop)]
  change (∫ p, g p ∂_) = _
  rw [integral_prod g hi]
  have he (n : ℕ) : (∫ w : ℕ → ℝ, g (n,w) ∂Measure.infinitePi (fun _ : ℕ => (ν : Measure ℝ))) = m^n :=
    (poisson_fixed_mark_mgf (ν : Measure ℝ) t hν n).2
  simp_rw [he]
  rw [integral_poissonMeasure' hpow]
  have h (n : ℕ) : Real.exp (-(r : ℝ)) * (r : ℝ)^n / n.factorial * m^n =
      Real.exp (-(r : ℝ)) * (((r : ℝ)*m)^n/n.factorial) := by rw [mul_pow]; ring
  simp_rw [smul_eq_mul,h]
  rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp ((r:ℝ)*m)).tsum_eq,
    ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
  congr 1
  ring

end Diffuse
