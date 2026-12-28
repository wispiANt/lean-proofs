module

public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Joined.SectionCoupling

@[expose] public section

/-! Mixing the conditional row couplings preserves the type law and the
independent standard Gaussian marginal. -/

open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

noncomputable section

namespace Diffuse

variable {T X Y : Type*} [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
  [MeasurableSpace X] [MeasurableSpace Y]

def sectionTypeMixture (π : PMF T) (μ : T → Measure (X × Y)) :
    Measure (T × (X × Y)) :=
  Measure.sum fun τ => π τ • (μ τ).map (fun z => (τ,z))

theorem sectionTypeMixture_apply (π : PMF T) (μ : T → Measure (X × Y))
    (S : Set (T × (X × Y))) (hS : MeasurableSet S) :
    sectionTypeMixture π μ S = ∑ τ, π τ * μ τ ((fun z => (τ,z)) ⁻¹' S) := by
  unfold sectionTypeMixture
  rw [Measure.sum_apply _ hS,tsum_fintype]
  apply sum_congr rfl
  intro τ _
  have hm : Measurable (fun z : X × Y => (τ,z)) := by fun_prop
  rw [Measure.smul_apply,Measure.map_apply hm hS]
  rfl

theorem sectionTypeMixture_prob (π : PMF T) (μ : T → Measure (X × Y))
    (hμ : ∀ τ, IsProbabilityMeasure (μ τ)) :
    IsProbabilityMeasure (sectionTypeMixture π μ) := by
  refine ⟨?_⟩
  rw [sectionTypeMixture_apply _ _ _ MeasurableSet.univ]
  simp only [preimage_univ,measure_univ,mul_one]
  simpa only [tsum_fintype] using π.tsum_coe

theorem sectionTypeMixture_gaussian_marginal (π : PMF T) (μ : T → Measure (X × Y))
    (γ : Measure Y) [SFinite γ] (hμ : ∀ τ, (μ τ).map Prod.snd = γ) :
    (sectionTypeMixture π μ).map (fun p => (p.1,p.2.2)) = π.toMeasure.prod γ := by
  have hm : Measurable (fun p : T × (X × Y) => (p.1,p.2.2)) := by fun_prop
  ext S hS
  rw [Measure.map_apply hm hS,sectionTypeMixture_apply _ _ _ (hm hS),Measure.prod_apply hS]
  have he (τ : T) :
      μ τ ((fun z => (τ,z)) ⁻¹' ((fun p => (p.1,p.2.2)) ⁻¹' S)) =
        γ ((fun g => (τ,g)) ⁻¹' S) := by
    have hB : MeasurableSet ((fun g : Y => (τ,g)) ⁻¹' S) := (show Measurable (fun g : Y => (τ,g)) by fun_prop) hS
    rw [← hμ τ,Measure.map_apply measurable_snd hB]
    rfl
  simp_rw [he]
  rw [lintegral_fintype]
  exact sum_congr rfl fun τ _ => by rw [π.toMeasure_apply_singleton _ (measurableSet_singleton _),mul_comm]

theorem sectionTypeMixture_row_marginal (π : PMF T) (μ : T → Measure (X × Y))
    (κ : T → Measure X) (hμ : ∀ τ, (μ τ).map Prod.fst = κ τ) :
    (sectionTypeMixture π μ).map (fun p => (p.1,p.2.1)) =
      Measure.sum fun τ => π τ • (κ τ).map (fun x => (τ,x)) := by
  have hm : Measurable (fun p : T × (X × Y) => (p.1,p.2.1)) := by fun_prop
  ext S hS
  rw [Measure.map_apply hm hS,sectionTypeMixture_apply _ _ _ (hm hS),Measure.sum_apply _ hS,tsum_fintype]
  refine sum_congr rfl fun τ _ => ?_
  have hj : Measurable (fun x : X => (τ,x)) := by fun_prop
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply hj hS,
    ← hμ τ,Measure.map_apply measurable_fst (hj hS)]
  rfl

theorem sectionTypeMixture_failure (π : PMF T) (μ : T → Measure (X × Y))
    (Bad : T → Set (X × Y)) (hBad : ∀ τ, MeasurableSet (Bad τ))
    (discard : Finset T) (b : ℝ≥0∞)
    (hμ : ∀ τ, IsProbabilityMeasure (μ τ)) (hBound : ∀ τ ∉ discard, μ τ (Bad τ) ≤ b) :
    sectionTypeMixture π μ {z | z.2 ∈ Bad z.1} ≤ π.toMeasure discard+b := by
  classical
  have hS : MeasurableSet {z : T × (X × Y) | z.2 ∈ Bad z.1} := by
    have hset : {z : T × (X × Y) | z.2 ∈ Bad z.1} = ⋃ τ, ({τ} : Set T) ×ˢ Bad τ := by
      ext z
      simp
    rw [hset]
    exact MeasurableSet.iUnion fun τ => (measurableSet_singleton τ).prod (hBad τ)
  rw [sectionTypeMixture_apply _ _ _ hS,π.toMeasure_apply_finset]
  have hpre (τ : T) : (fun z => (τ,z)) ⁻¹' {z : T × (X × Y) | z.2 ∈ Bad z.1} = Bad τ := rfl
  simp_rw [hpre]
  rw [← sum_filter_add_sum_filter_not (s := univ) (p := (· ∈ discard))]
  rw [filter_mem_eq_inter, Finset.univ_inter]
  refine add_le_add (sum_le_sum fun τ _ =>
    (by
      have h : μ τ (Bad τ) ≤ 1 := prob_le_one
      calc
        _ ≤ π τ*1 := mul_le_mul_right h _
        _ = _ := mul_one _)) ?_
  calc
    _ ≤ ∑ τ ∈ univ.filter (· ∉ discard), π τ*b :=
      sum_le_sum fun τ h => mul_le_mul_right (hBound τ ((mem_filter.mp h).2)) _
    _ ≤ ∑ τ, π τ*b := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => bot_le)
    _ = b := by
      have hπ : (∑ τ, π τ) = 1 := by simpa only [tsum_fintype] using π.tsum_coe
      rw [← sum_mul,hπ,one_mul]

end Diffuse
