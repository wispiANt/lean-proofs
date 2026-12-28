module

public import Joined.SectionTestTV
public import Joined.TestLaw

@[expose] public section

/-! The actual count law under the assumed total variation approximation. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory ENNReal NNReal
noncomputable section

namespace Diffuse

def sectionPoissonCounts {ι : Type*} [Fintype ι] (rate : ι → ℝ≥0) : Measure (ι → ℝ) :=
  Measure.pi (fun i => Po(ℝ, rate i))

instance sectionPoissonCounts_isProbability {ι : Type*} [Fintype ι] (rate : ι → ℝ≥0) :
    IsProbabilityMeasure (sectionPoissonCounts rate) := by
  unfold sectionPoissonCounts
  infer_instance

def sectionCountScore {ι : Type*} [Fintype ι] (rate : ι → ℝ≥0) (b : ι → ℝ)
    (x : ι → ℝ) : ℝ :=
  ∑ i, (b i*x i + -(b i*rate i))

theorem sectionCountScore_measurable {ι : Type*} [Fintype ι] (rate : ι → ℝ≥0) (b : ι → ℝ) :
    Measurable (sectionCountScore rate b) := by
  unfold sectionCountScore
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i : Measurable (fun x : ι → ℝ => x i)).const_mul _).add_const _

theorem sectionCountScore_model {ι : Type*} [Fintype ι] (rate : ι → ℝ≥0) (b : ι → ℝ) :
    (sectionPoissonCounts rate).map (sectionCountScore rate b) = centeredPoissonSum rate b := by
  let f (i : ι) (x : ℝ) := b i*x + -(b i*rate i)
  let g (x : ι → ℝ) (i : ι) := f i (x i)
  have hm : Measurable g := measurable_pi_iff.mpr (fun i => by
    unfold g f
    exact ((measurable_pi_apply i).const_mul _).add_const _)
  have h := Measure.pi_map_pi (μ := fun i => Po(ℝ, rate i)) (f := f)
    (fun i => (show Measurable (f i) by unfold f; fun_prop).aemeasurable)
  change (sectionPoissonCounts rate).map g = Measure.pi (fun i => centeredPoisson (rate i) (b i)) at h
  rw [centeredPoissonSum,← h,Measure.map_map (by fun_prop) hm]
  rfl

def sectionActualTest {ι : Type*} [Fintype ι] (rate : ι → ℝ≥0) (b : ι → ℝ) (v : ℝ≥0)
    (μ : ProbabilityMeasure (ι → ℝ)) : ProbabilityMeasure ℝ :=
  let f (z : (ι → ℝ) × ℝ) := sectionCountScore rate b z.1+z.2
  ⟨((μ : Measure (ι → ℝ)).prod (gaussianReal 0 v)).map f,
    (Measure.isProbabilityMeasure_map_iff
      (((sectionCountScore_measurable rate b).comp measurable_fst).add measurable_snd).aemeasurable).mpr inferInstance⟩

theorem sectionActualTest_model {ι : Type*} [Fintype ι]
    (rate : ι → ℝ≥0) (b : ι → ℝ) (v : ℝ≥0) :
    sectionActualTest rate b v ⟨sectionPoissonCounts rate,inferInstance⟩ = poissonGaussianTest rate b v := by
  apply ProbabilityMeasure.toMeasure_injective
  let f (z : (ι → ℝ) × ℝ) := sectionCountScore rate b z.1+z.2
  let g := Prod.map (sectionCountScore rate b) (@id ℝ)
  have hm : Measurable g := (sectionCountScore_measurable rate b).prodMap measurable_id
  let z (p : ℝ × ℝ) := p.1+p.2
  have hz : Measurable z := by fun_prop
  change ((sectionPoissonCounts rate).prod (gaussianReal 0 v)).map (z ∘ g) =
    ((centeredPoissonSum rate b).prod (gaussianReal 0 v)).map z
  rw [← Measure.map_map hz hm,show
    ((sectionPoissonCounts rate).prod (gaussianReal 0 v)).map g =
      (centeredPoissonSum rate b).prod (gaussianReal 0 v) from by
    rw [← Measure.map_prod_map _ _ (sectionCountScore_measurable rate b) measurable_id,
      Measure.map_id,sectionCountScore_model]]

set_option maxHeartbeats 750000 in
theorem sectionActualTest_cut_tendsto {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (rate : ∀ n, ι n → ℝ≥0) (b : ∀ n, ι n → ℝ) (v : ℕ → ℝ≥0) (ε cut : ℕ → ℝ)
    (μ : ∀ n, ProbabilityMeasure (ι n → ℝ))
    (hvar : ∀ n, (v n : ℝ) + ∑ i, (rate n i : ℝ)*(b n i)^2 = 1)
    (hε : ∀ n, 0 ≤ ε n) (hb : ∀ n i, |b n i| ≤ ε n) (hsmall : Tendsto ε atTop (𝓝 0))
    (hTV : Tendsto (fun n => tvDist (μ n : Measure (ι n → ℝ)) (sectionPoissonCounts (rate n))) atTop (𝓝 0))
    (hcut : Tendsto cut atTop (𝓝 0)) :
    Tendsto (fun n => cdf (sectionActualTest (rate n) (b n) (v n) (μ n) : Measure ℝ) (cut n))
      atTop (𝓝 (1/2)) := by
  let actual (n : ℕ) := sectionActualTest (rate n) (b n) (v n) (μ n)
  let model (n : ℕ) := poissonGaussianTest (rate n) (b n) (v n)
  have hcmp (n : ℕ) (x : ℝ) : |cdf (actual n : Measure ℝ) x-cdf (model n : Measure ℝ) x| ≤
      tvDist (μ n : Measure (ι n → ℝ)) (sectionPoissonCounts (rate n)) := by
    let ν : ProbabilityMeasure (ι n → ℝ) := ⟨sectionPoissonCounts (rate n),inferInstance⟩
    let F (z : (ι n → ℝ) × ℝ) := sectionCountScore (rate n) (b n) z.1+z.2
    have hm : Measurable F := ((sectionCountScore_measurable (rate n) (b n)).comp measurable_fst).add measurable_snd
    have he : model n = sectionActualTest (rate n) (b n) (v n) ν :=
      (sectionActualTest_model _ _ _).symm
    rw [he]
    have h := section_product_cut_tv (μ n : Measure _) (ν : Measure _)
      (gaussianReal 0 (v n)) F hm x
    change |cdf (actual n : Measure ℝ) x -
      cdf (sectionActualTest (rate n) (b n) (v n) ν : Measure ℝ) x| ≤ _ at h
    exact h
  have hcmp' (x : ℝ) : Tendsto (fun n => cdf (actual n : Measure ℝ) x-cdf (model n : Measure ℝ) x)
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_const_nhds.squeeze' hTV (Eventually.of_forall (fun _ => norm_nonneg _))
      (Eventually.of_forall fun n => ?_)
    rw [Real.norm_eq_abs]
    exact hcmp n x
  have hm : Tendsto model atTop (𝓝 (⟨gaussianReal 0 1,inferInstance⟩ : ProbabilityMeasure ℝ)) :=
    poissonGaussianTest_tendsto rate b v ε hvar hε hb hsmall
  exact testLaw_actual_cut_tendsto (actual := actual) (model := model) cut hm hcmp' hcut

end Diffuse
