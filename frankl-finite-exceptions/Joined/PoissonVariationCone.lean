module

public import Joined.PoissonDirectionMeasures

@[expose] public section

/-! A common supporting slope controls all finite weighted jump
directions and the threshold displacement. -/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

noncomputable section

namespace Diffuse

def poissonRemovable (κ ν : Measure ℝ) : Prop :=
  ∃ C : ℝ≥0, poissonDirectionWeight ν ≤ (C:ℝ≥0∞) • κ

def poissonVariationCone (κ : Measure ℝ) (P : ProbabilityMeasure ℝ) (b f : ℝ) :
    Set (ℝ × ℝ) :=
  {z | ∃ (νp νm : FiniteMeasure ℝ) (δ : ℝ),
    (νp : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0 ∧
    (νm : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0 ∧ poissonRemovable κ νm ∧
    (κ {0} = 0 → δ = 0) ∧
    z = (poissonDirectionMoment νp-poissonDirectionMoment νm+δ,
      poissonDirectionGain P b νp-poissonDirectionGain P b νm-δ*f)}

private theorem poissonRemovable_add {κ ν η : Measure ℝ}
    (hν : poissonRemovable κ ν) (hη : poissonRemovable κ η) :
    poissonRemovable κ (ν+η) := by
  obtain ⟨C,hC⟩ := hν
  obtain ⟨D,hD⟩ := hη
  refine ⟨C+D,?_⟩
  rw [poisson_direction_weight_add,ENNReal.coe_add,add_smul]
  exact add_le_add hC hD

private theorem poissonRemovable_smul {κ ν : Measure ℝ} (c : ℝ≥0)
    (hν : poissonRemovable κ ν) : poissonRemovable κ ((c:ℝ≥0∞) • ν) := by
  obtain ⟨C,hC⟩ := hν
  refine ⟨c*C,?_⟩
  rw [poisson_direction_weight_smul,ENNReal.coe_mul,mul_smul]
  intro A
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_right (hC A) _

private theorem poissonVariationCone_add (κ : Measure ℝ) (P : ProbabilityMeasure ℝ) (b f : ℝ) :
    ∀ x ∈ poissonVariationCone κ P b f, ∀ y ∈ poissonVariationCone κ P b f,
      x+y ∈ poissonVariationCone κ P b f := by
  rintro x ⟨ap,am,δ,hap,ham,ha,hδ,rfl⟩ y ⟨bp,bm,ε,hbp,hbm,hb,hε,rfl⟩
  refine ⟨ap+bp,am+bm,δ+ε,?_,?_,?_,?_,?_⟩
  · change ((ap : Measure ℝ)+(bp : Measure ℝ)) _ = 0
    rw [Measure.add_apply,hap,hbp,add_zero]
  · change ((am : Measure ℝ)+(bm : Measure ℝ)) _ = 0
    rw [Measure.add_apply,ham,hbm,add_zero]
  · exact poissonRemovable_add ha hb
  · intro hz
    rw [hδ hz,hε hz,add_zero]
  · rw [show ((ap+bp : FiniteMeasure ℝ) : Measure ℝ) = (ap : Measure ℝ)+(bp : Measure ℝ) from rfl,
      show ((am+bm : FiniteMeasure ℝ) : Measure ℝ) = (am : Measure ℝ)+(bm : Measure ℝ) from rfl,
      poisson_direction_moment_add _ _ hap hbp,poisson_direction_moment_add _ _ ham hbm,
      poisson_direction_gain_add,poisson_direction_gain_add]
    apply Prod.ext <;> dsimp <;> ring

private theorem poissonVariationCone_smul (κ : Measure ℝ) (P : ProbabilityMeasure ℝ) (b f : ℝ)
    (c : ℝ) (hc : 0 < c) :
    ∀ x ∈ poissonVariationCone κ P b f, c • x ∈ poissonVariationCone κ P b f := by
  rintro x ⟨ap,am,δ,hap,ham,ha,hδ,rfl⟩
  let C := c.toNNReal
  have hc' : (C:ℝ) = c := Real.coe_toNNReal _ hc.le
  refine ⟨C • ap,C • am,c*δ,?_,?_,?_,?_,?_⟩
  · change (((C:ℝ≥0∞) • (ap : Measure ℝ)) : Measure ℝ) _ = 0
    rw [Measure.smul_apply,hap,smul_zero]
  · change (((C:ℝ≥0∞) • (am : Measure ℝ)) : Measure ℝ) _ = 0
    rw [Measure.smul_apply,ham,smul_zero]
  · exact poissonRemovable_smul C ha
  · intro hz
    rw [hδ hz,mul_zero]
  · rw [show ((C • ap : FiniteMeasure ℝ) : Measure ℝ) = (C:ℝ≥0∞) • (ap : Measure ℝ) from rfl,
      show ((C • am : FiniteMeasure ℝ) : Measure ℝ) = (C:ℝ≥0∞) • (am : Measure ℝ) from rfl,
      poisson_direction_moment_smul,poisson_direction_moment_smul,
      poisson_direction_gain_smul,poisson_direction_gain_smul,hc']
    apply Prod.ext <;> dsimp <;> ring

private theorem poissonRemovable_perturbation (κ : Measure ℝ) (Q : ProbabilityMeasure ℝ) (r : ℝ≥0)
    (h : poissonRemovable κ ((r:ℝ≥0∞) • (Q : Measure ℝ))) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), poissonAddedComponent (t*(r:ℝ)).toNNReal Q ≤ κ := by
  obtain ⟨C,hC⟩ := h
  have htC : Tendsto (fun t : ℝ => t*(C:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [id_eq,zero_mul] using
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).mul_const (C:ℝ)
  filter_upwards [htC.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),self_mem_nhdsWithin]
    with t htC' ht
  change 0 < t at ht
  let t₀ := t.toNNReal
  have ht₀ : (t₀:ℝ) = t := Real.coe_toNNReal _ ht.le
  have he : (t*(r:ℝ)).toNNReal = t₀*r := by
    apply NNReal.coe_injective
    change ((t*(r:ℝ)).toNNReal:ℝ) = (t₀:ℝ)*(r:ℝ)
    rw [Real.coe_toNNReal _ (by positivity),ht₀]
  have hprod : (t₀*C : ℝ≥0) ≤ 1 := by exact_mod_cast
    (show (t₀:ℝ)*(C:ℝ) ≤ 1 by rw [ht₀]; exact htC'.le)
  rw [he,← poisson_direction_weight_added,ENNReal.coe_mul,mul_smul,poisson_direction_weight_smul]
  refine le_trans (b := (t₀:ℝ≥0∞) • ((C:ℝ≥0∞) • κ)) ?_ ?_
  · intro A
    rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_right (hC A) _
  · rw [← mul_smul,← ENNReal.coe_mul]
    intro A
    rw [Measure.smul_apply,smul_eq_mul]
    exact mul_le_of_le_one_left' (by exact_mod_cast hprod)

theorem poisson_maximum_common_slope (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (P : ProbabilityMeasure ℝ) (hP : IsJumpLaw κ P)
    (d : ℝ) (hd : 0 < d) (hmax : poissonMaximizes κ P d) :
    ∃ f L : ℝ, L ∈ Icc (poissonSlopeLo d) (poissonSlopeHi d) ∧
      (κ {0} ≠ 0 → HasDerivAt (cdf (P : Measure ℝ)) f (-d)) ∧
      ∀ z ∈ poissonVariationCone κ P (-d) f, z.2 ≤ -L*z.1 := by
  have hDiff : ∃ f : ℝ, κ {0} ≠ 0 →
      Continuous (cdf (P : Measure ℝ)) ∧ HasDerivAt (cdf (P : Measure ℝ)) f (-d) := by
    by_cases hz : κ {0} = 0
    · exact ⟨0,fun h => (h hz).elim⟩
    · obtain ⟨f,_,hf⟩ := poisson_gaussian_tail_derivative κ hκ P hP hz
      have hEq : (fun y => (P : Measure ℝ).real (Iic y)) = cdf (P : Measure ℝ) :=
        funext fun x => (cdf_eq_real _ x).symm
      simp_rw [hEq] at hf
      exact ⟨f (-d),fun _ => ⟨continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt,hf (-d)⟩⟩
  obtain ⟨f,hf⟩ := hDiff
  let K := poissonVariationCone κ P (-d) f
  have hab : poissonSlopeLo d ≤ poissonSlopeHi d := by
    unfold poissonSlopeLo poissonSlopeHi
    split_ifs with h h' h'
    · exact le_rfl
    · exact (h' h.le).elim
    · exact Real.exp_nonneg _
    · exact le_rfl
  have hMax : ∀ z ∈ K, z.2 ≤ max (-poissonSlopeLo d*z.1) (-poissonSlopeHi d*z.1) := by
    rintro z ⟨ap,am,δ,hap,ham,hrem,hδ,rfl⟩
    obtain ⟨rp,Qp,hp,hQp⟩ := poisson_direction_normalize ap hap
    obtain ⟨rm,Qm,hm,hQm⟩ := poisson_direction_normalize am ham
    have hAllowed := poissonRemovable_perturbation κ Qm rm (hm ▸ hrem)
    have hSmooth : δ = 0 ∨ (Continuous (cdf (P : Measure ℝ)) ∧
        HasDerivAt (cdf (P : Measure ℝ)) f (-d)) := by
      by_cases h : κ {0} = 0
      · exact Or.inl (hδ h)
      · exact Or.inr (hf h)
    have h := poisson_maximum_signed_direction κ hκ P hP d hd hmax Qp Qm hQp hQm rp rm δ f hAllowed hSmooth
    dsimp only
    rw [hp,hm,poisson_direction_moment_smul,poisson_direction_moment_smul,
      poisson_direction_gain_smul,poisson_direction_gain_smul,
      poisson_direction_gain_probability,poisson_direction_gain_probability]
    exact h
  obtain ⟨L,hL,hLin⟩ := poisson_first_variation_slope K _ _ hab
    (poissonVariationCone_add κ P (-d) f) (poissonVariationCone_smul κ P (-d) f) hMax
  exact ⟨f,L,hL,fun h => (hf h).2,hLin⟩

end Diffuse
