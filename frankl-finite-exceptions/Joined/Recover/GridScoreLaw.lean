module

public import Joined.PoissonGridLaw
public import Joined.Recover.SectionData

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Diffuse
open scoped NNReal ENNReal

namespace Window.Recover

noncomputable def endCellRate (r B : ℕ) (c : EndCell B) : ℝ≥0 :=
  ⟨(endCut r B (c.2.val+1)-endCut r B c.2.val : ℕ)/(r : ℝ),
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩

noncomputable def independentCounts (r B : ℕ) : Measure (EndCell B → ℕ) :=
  Measure.pi (fun c => poissonMeasure (endCellRate r B c))

instance independentCounts_probability (r B : ℕ) : IsProbabilityMeasure (independentCounts r B) := by
  unfold independentCounts
  infer_instance

theorem endPoissonLaw_eq (r B : ℕ) :
    endPoissonLaw r B = (independentCounts r B).map encodeEndCounts := rfl

noncomputable def gridCountScore {ι : Type*} [Fintype ι] (rate : ι → ℝ≥0)
    (b : ι → ℝ) (x : ι → ℕ) : ℝ :=
  ∑ c, b c*((x c : ℝ)-(rate c : ℝ))

noncomputable def gaussianScoreVariance {n : ℕ} (v : Vec n) : ℝ≥0 :=
  ⟨‖v‖^2,sq_nonneg _⟩

theorem gaussian_linear_score {n : ℕ} (v : Vec n) :
    (stdGaussian (Vec n)).map (inner ℝ v) = gaussianReal 0 (gaussianScoreVariance v) := by
  let L : StrongDual ℝ (Vec n) := innerSL ℝ v
  change (stdGaussian (Vec n)).map L = _
  rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,variance_dual_stdGaussian]
  have h : ‖L‖ = ‖v‖ := by unfold L; simp
  rw [h]
  congr 1
  apply NNReal.eq
  exact Real.coe_toNNReal _ (sq_nonneg _)

theorem poisson_count_score_law {ι : Type*} [Fintype ι] (rate : ι → ℝ≥0)
    (b : ι → ℝ) :
    (Measure.pi fun c => poissonMeasure (rate c)).map (gridCountScore rate b) =
      centeredPoissonSum rate b := by
  let μ (c : ι) := poissonMeasure (rate c)
  let f (c : ι) (k : ℕ) := b c*((k : ℝ)-(rate c : ℝ))
  have hf (c : ι) : Measurable (f c) := Measurable.of_discrete
  have he (c : ι) : (μ c).map (f c) = centeredPoisson (rate c) (b c) := by
    unfold centeredPoisson
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext k
    simp only [f,Function.comp_apply]
    ring
  haveI (c : ι) : IsProbabilityMeasure ((μ c).map (f c)) := by unfold μ; infer_instance
  have hM := Measure.pi_map_pi (μ := μ) (f := f) (fun c => (hf c).aemeasurable)
  change (Measure.pi μ).map (gridCountScore rate b) = _
  rw [show gridCountScore rate b = (fun y : ι → ℝ => ∑ c, y c) ∘ (fun x c => f c (x c)) from rfl]
  have hOut : Measurable (fun y : ι → ℝ => ∑ c, y c) :=
    Finset.measurable_sum univ fun c _ => measurable_pi_apply c
  have hIn : Measurable (fun (x : ι → ℕ) c => f c (x c)) :=
    Measurable.of_eval fun c => (hf c).comp (measurable_pi_apply c)
  rw [← Measure.map_map hOut hIn,hM]
  simp only [he,centeredPoissonSum]

theorem grid_vector_score_law {ι : Type*} [Fintype ι] (rate : ι → ℝ≥0)
    (b : ι → ℝ) {n : ℕ} (v : Vec n) :
    ((Measure.pi fun c => poissonMeasure (rate c)).prod (stdGaussian (Vec n))).map
       (fun x => gridCountScore rate b x.1+inner ℝ v x.2) =
      poissonGaussianTest rate b (gaussianScoreVariance v) := by
  let μ : Measure (ι → ℕ) := Measure.pi fun c => poissonMeasure (rate c)
  let γ := stdGaussian (Vec n)
  let F := Prod.map (gridCountScore rate b) (inner ℝ v)
  have hS : Measurable (gridCountScore rate b) := Measurable.of_discrete
  have hv : Measurable (inner ℝ v : Vec n → ℝ) := by fun_prop
  have hF : Measurable F := hS.prodMap hv
  change (μ.prod γ).map ((fun p : ℝ × ℝ => p.1+p.2) ∘ F) = _
  rw [← Measure.map_map (by fun_prop) hF]
  unfold F
  rw [← Measure.map_prod_map μ γ hS hv,poisson_count_score_law rate b,gaussian_linear_score v]
  rfl

end Window.Recover
