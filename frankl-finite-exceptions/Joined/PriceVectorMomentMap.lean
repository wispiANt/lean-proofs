module

public import Joined.PriceDirectionSupport
public import Joined.PriceMeanCorrection

@[expose] public section

/-! The Hilbert-space moment map used to reweight the selected sphere. -/

open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace Diffuse

def priceVectorMomentMap {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {n : ℕ} (g : Fin n → Lp ℝ 2 μ) : Lp ℝ 2 μ →L[ℝ] Vec n :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun k => innerSL ℝ (g k))))

theorem priceVectorMomentMap_apply_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {n : ℕ} (g : Ω → Vec n)
    (hg : ∀ k, MemLp (fun x => g x k) 2 μ) (w : Lp ℝ 2 μ)
    (hi : Integrable (fun x => w x • g x) μ) :
    priceVectorMomentMap μ (fun k => (hg k).toLp _) w = ∫ x, w x • g x ∂μ := by
  ext k
  change inner ℝ ((hg k).toLp _) w = (∫ x, w x • g x ∂μ) k
  let L := PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin n => ℝ) k
  change inner ℝ ((hg k).toLp _) w = L (∫ x, w x • g x ∂μ)
  rw [L2.inner_def,← L.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [(hg k).coeFn_toLp] with x hx
  simp only [hx,RCLike.inner_apply',conj_trivial,L,map_smul,
    PiLp.proj_apply,smul_eq_mul]
  exact mul_comm _ _

theorem price_vector_reweight_mean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {n : ℕ}
    (g : Ω → Vec n) (hg : Measurable g) (hgb : ∀ᵐ x ∂μ, ‖g x‖ ≤ 1)
    (c κ : ℝ) (hκ : 0 < κ)
    (hm : ‖∫ x, g x ∂μ‖ < κ*c)
    (hdir : ∀ v : Vec n, ‖v‖ = 1 → c ≤ ∫ x, max 0 ⟪v,g x⟫ ∂μ) :
    ∃ θ : Ω → ℝ, Measurable θ ∧ (∀ x, 1-κ ≤ θ x ∧ θ x ≤ 1) ∧
      ∫ x, θ x • g x ∂μ = 0 := by
  let m := ∫ x, g x ∂μ
  have hgi : Integrable g μ := (integrable_const 1).mono' hg.aestronglyMeasurable hgb
  have hgl (k : Fin n) : MemLp (fun x => g x k) 2 μ := by
    have hm : Measurable (fun x => g x k) := (by fun_prop : Measurable (fun y : Vec n => y k)).comp hg
    apply (memLp_top_of_bound hm.aestronglyMeasurable 1 ?_).mono_exponent le_top
    filter_upwards [hgb] with x hx
    exact (PiLp.norm_apply_le (g x) k).trans hx
  let L := priceVectorMomentMap μ (fun k => (hgl k).toLp _)
  have hL (w : Lp ℝ 2 μ) (hw : ∀ᵐ x ∂μ, 0 ≤ w x ∧ w x ≤ 1) :
      Integrable (fun x => w x • g x) μ ∧ L w = ∫ x, w x • g x ∂μ := by
    have hi : Integrable (fun x => w x • g x) μ := by
      apply (integrable_const 1).mono' (Lp.aestronglyMeasurable w |>.smul hg.aestronglyMeasurable)
      filter_upwards [hw,hgb] with x hx hG
      change ‖w x • g x‖ ≤ 1
      rw [norm_smul,Real.norm_of_nonneg hx.1]
      exact (mul_le_mul hx.2 hG (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact ⟨hi,priceVectorMomentMap_apply_integral μ g hgl w hi⟩
  have hWitness (v : Vec n) (hv : ‖v‖ = 1) : ∃ w : Lp ℝ 2 μ,
      (∀ᵐ x ∂μ, 0 ≤ w x ∧ w x ≤ 1) ∧ c ≤ ⟪v,L w⟫ := by
    let S : Set Ω := {x | 0 ≤ ⟪v,g x⟫}
    have hS : MeasurableSet S := measurableSet_le measurable_const
      ((innerSL ℝ v).continuous.measurable.comp hg)
    let w := indicatorConstLp 2 hS (measure_ne_top μ S) (1:ℝ)
    have hw : ∀ᵐ x ∂μ, w x = S.indicator (fun _ => (1:ℝ)) x :=
      indicatorConstLp_coeFn (p := 2) (hs := hS) (hμs := measure_ne_top μ S) (c := (1:ℝ))
    have hw₀ : ∀ᵐ x ∂μ, 0 ≤ w x ∧ w x ≤ 1 := by
      filter_upwards [hw] with x hx
      rw [hx]
      by_cases h : x ∈ S <;> simp [h]
    refine ⟨w,hw₀,(hdir v hv).trans_eq ?_⟩
    obtain ⟨hi,he⟩ := hL w hw₀
    rw [he]
    change _ = (innerSL ℝ v) (∫ x, w x • g x ∂μ)
    rw [← (innerSL ℝ v).integral_comp_comm hi]
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    rw [hx]
    by_cases hs : x ∈ S
    · rw [indicator_of_mem hs,one_smul,max_eq_right hs]
      rfl
    · rw [indicator_of_notMem hs,zero_smul,map_zero,max_eq_left (le_of_not_ge hs)]
  obtain ⟨w,hw,he⟩ := price_mean_correction_finite μ L m c κ hκ hm hWitness
  obtain ⟨hi,hLw⟩ := hL w hw
  let q := (Lp.aestronglyMeasurable w).mk w
  let θ (x : Ω) := 1-κ*max 0 (min 1 (q x))
  have hq : Measurable q := (Lp.aestronglyMeasurable w).stronglyMeasurable_mk.measurable
  refine ⟨θ,measurable_const.sub
    ((measurable_const.max (measurable_const.min hq)).const_mul κ),?_,?_⟩
  · intro x
    have h₀ : 0 ≤ max 0 (min 1 (q x)) := le_max_left _ _
    have h₁ : max 0 (min 1 (q x)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    change 1-κ ≤ 1-κ*max 0 (min 1 (q x)) ∧ 1-κ*max 0 (min 1 (q x)) ≤ 1
    constructor
    · linarith only [mul_le_mul_of_nonneg_left h₁ hκ.le]
    · linarith only [mul_nonneg hκ.le h₀]
  have hθ : (fun x => θ x • g x) =ᵐ[μ] fun x => g x-κ • (w x • g x) := by
    filter_upwards [(Lp.aestronglyMeasurable w).ae_eq_mk,hw] with x hq' hx
    change (1-κ*max 0 (min 1 (q x))) • g x = _
    change w x = q x at hq'
    rw [← hq',min_eq_right hx.2,max_eq_right hx.1,sub_smul,one_smul,mul_smul]
  rw [integral_congr_ae hθ]
  have hK : Integrable (fun x => κ • (w x • g x)) μ := hi.smul κ
  rw [integral_sub hgi hK]
  change m - ∫ x, κ • (w x • g x) ∂μ = 0
  rw [integral_smul,← hLw,he,sub_self]

end Diffuse
