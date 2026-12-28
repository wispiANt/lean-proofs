module

public import Joined.WindowMerge.ContinuousSplitIntegral
public import Joined.WindowMerge.CutoffSurvivalFubini

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace WindowMerge

noncomputable section

open scoped Classical in
theorem integrated_split_comparison_supported {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Ω → ℝ) (P : Ω → ℝ → Prop) (P₀ : Ω' → ℝ → Prop)
    (b u : ℝ) (hbu : b ≤ u)
    (φ φ' : ℝ → ℝ) (hd : ∀ s, HasDerivAt φ (φ' s) s)
    (hP : ∀ᵐ x ∂μ, Antitone (P x)) (hP₀ : ∀ᵐ y ∂ν, Antitone (P₀ y))
    (hm : MeasurableSet {q : Ω × ℝ | P q.1 q.2})
    (hm₀ : MeasurableSet {q : Ω' × ℝ | P₀ q.1 q.2})
    (hφ : ∀ x, IntervalIntegrable (fun t => φ' (X x+t)) volume b u)
    (hbase : Integrable (fun x => φ (X x+b)) μ) :
    let Y (x : Ω) := parentClipCutoff (P x) b u
    let Y₀ (y : Ω') := parentClipCutoff (P₀ y) b u
    Measurable Y → Measurable Y₀ →
    Integrable (fun q : Ω × ℝ => if q.2 ≤ Y q.1 then φ' (X q.1+q.2) else 0)
      (μ.prod (volume.restrict (Ioc b u))) →
    Integrable (fun q : (Ω × Ω') × ℝ => if q.2 ≤ Y₀ q.1.2 then φ' (X q.1.1+q.2) else 0)
      ((μ.prod ν).prod (volume.restrict (Ioc b u))) →
    ∀ Q D : ℝ → ℝ, IntervalIntegrable Q volume b u → IntervalIntegrable D volume b u →
    (∀ᵐ t ∂volume.restrict (Ioc b u),
      (∫ x, if P x t then φ' (X x+t) else 0 ∂μ) -
      (∫ y, if P₀ y t then 1 else 0 ∂ν)*(∫ x, φ' (X x+t) ∂μ) = Q t+D t) →
    (∫ x, φ (X x+Y x) ∂μ) - (∫ q, φ (X q.1+Y₀ q.2) ∂μ.prod ν) =
      (∫ t in b..u, Q t)+(∫ t in b..u, D t) := by
  intro Y Y₀ hmY hmY₀ hI hI₀ Q D hQ hD hSlice
  let X₀ (q : Ω × Ω') := X q.1
  let Z₀ (q : Ω × Ω') := Y₀ q.2
  have hbase₀ : Integrable (fun q => φ (X₀ q+b)) (μ.prod ν) := by
    exact measurePreserving_fst.integrable_comp_of_integrable hbase
  have hsame : (∫ q, φ (X₀ q+b) ∂μ.prod ν) = ∫ x, φ (X x+b) ∂μ := by
    simpa only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using
      (integral_fun_fst (μ := μ) (ν := ν) (fun x => φ (X x+b)))
  rw [random_split_cutoff_fubini μ X Y b u hbu φ φ' hd
    (fun x => parent_clip_cutoff_mem (P x) b u hbu) hφ hbase hI,
    random_split_cutoff_fubini (μ.prod ν) X₀ Z₀ b u hbu φ φ' hd
    (fun q => parent_clip_cutoff_mem (P₀ q.2) b u hbu) (fun q => hφ q.1) hbase₀ hI₀,hsame]
  let K (t : ℝ) := ∫ x, if t ≤ Y x then φ' (X x+t) else 0 ∂μ
  let G (t : ℝ) := ∫ q, if t ≤ Z₀ q then φ' (X₀ q+t) else 0 ∂μ.prod ν
  have hK : IntervalIntegrable K volume b u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hbu).2 hI.integral_prod_right
  have hG : IntervalIntegrable G volume b u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hbu).2 hI₀.integral_prod_right
  change _ + (∫ t in b..u, K t) - (_ + ∫ t in b..u, G t) = _
  rw [add_sub_add_left_eq_sub,← intervalIntegral.integral_sub hK hG,← intervalIntegral.integral_add hQ hD]
  simp_rw [intervalIntegral.integral_of_le hbu]
  apply integral_congr_ae
  have ht := cutoff_pass_slice_ae_supported μ P b u hbu hP hmY hm (fun x t => φ' (X x+t))
  have ht₀ := cutoff_pass_slice_ae_supported ν P₀ b u hbu hP₀ hmY₀ hm₀ (fun _ _ => (1:ℝ))
  filter_upwards [hSlice,ht,ht₀] with t hsl hKt hGt
  have hprod : G t =
      (∫ y, if t ≤ Y₀ y then (1:ℝ) else 0 ∂ν)*(∫ x, φ' (X x+t) ∂μ) := by
    have he : (fun q : Ω × Ω' => if t ≤ Z₀ q then φ' (X₀ q+t) else 0) =
        fun q => (φ' (X q.1+t))*(if t ≤ Y₀ q.2 then 1 else 0) := by
      funext q
      simp only [Z₀,X₀,mul_ite,mul_one,mul_zero]
    unfold G
    rw [he]
    exact (integral_prod_mul (μ := μ) (ν := ν) (fun x => φ' (X x+t))
      (fun y => if t ≤ Y₀ y then (1:ℝ) else 0)).trans (mul_comm _ _)
  change K t-G t = Q t+D t
  rw [hprod,hGt]
  rw [show K t = (∫ x, if P x t then φ' (X x+t) else 0 ∂μ) from hKt]
  exact hsl

open scoped Classical in
/-- Integrate the relative-time slice comparisons for the
continuous cutoffs. The reference term uses two independent
coordinates with the first cutoff on the first coordinate. -/
theorem integrated_split_comparison {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Ω → ℝ) (P : Ω → ℝ → Prop) (P₀ : Ω' → ℝ → Prop)
    (b u : ℝ) (hbu : b ≤ u)
    (φ φ' : ℝ → ℝ) (hd : ∀ s, HasDerivAt φ (φ' s) s)
    (hP : ∀ x, Antitone (P x)) (hP₀ : ∀ y, Antitone (P₀ y))
    (hm : MeasurableSet {q : Ω × ℝ | P q.1 q.2})
    (hm₀ : MeasurableSet {q : Ω' × ℝ | P₀ q.1 q.2})
    (hφ : ∀ x, IntervalIntegrable (fun t => φ' (X x+t)) volume b u)
    (hbase : Integrable (fun x => φ (X x+b)) μ) :
    let Y (x : Ω) := parentClipCutoff (P x) b u
    let Y₀ (y : Ω') := parentClipCutoff (P₀ y) b u
    Integrable (fun q : Ω × ℝ => if q.2 ≤ Y q.1 then φ' (X q.1+q.2) else 0)
      (μ.prod (volume.restrict (Ioc b u))) →
    Integrable (fun q : (Ω × Ω') × ℝ => if q.2 ≤ Y₀ q.1.2 then φ' (X q.1.1+q.2) else 0)
      ((μ.prod ν).prod (volume.restrict (Ioc b u))) →
    ∀ Q D : ℝ → ℝ, IntervalIntegrable Q volume b u → IntervalIntegrable D volume b u →
    (∀ᵐ t ∂volume.restrict (Ioc b u),
      (∫ x, if P x t then φ' (X x+t) else 0 ∂μ) -
      (∫ y, if P₀ y t then 1 else 0 ∂ν)*(∫ x, φ' (X x+t) ∂μ) = Q t+D t) →
    (∫ x, φ (X x+Y x) ∂μ) - (∫ q, φ (X q.1+Y₀ q.2) ∂μ.prod ν) =
      (∫ t in b..u, Q t)+(∫ t in b..u, D t) := by
  intro Y Y₀
  exact integrated_split_comparison_supported μ ν X P P₀ b u hbu φ φ' hd
    (Filter.Eventually.of_forall hP) (Filter.Eventually.of_forall hP₀) hm hm₀ hφ hbase
    (measurable_parent_clip_cutoff P b u hbu hP fun z =>
      (measurable_id.prodMk measurable_const) hm)
    (measurable_parent_clip_cutoff P₀ b u hbu hP₀ fun z =>
      (measurable_id.prodMk measurable_const) hm₀)

end
end WindowMerge
