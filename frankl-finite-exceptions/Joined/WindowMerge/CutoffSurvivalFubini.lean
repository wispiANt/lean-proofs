module

public import Mathlib.MeasureTheory.Integral.Prod
public import Joined.WindowMerge.MeasurableClipCutoff

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace WindowMerge

noncomputable section

open scoped Classical in
theorem cutoff_pass_slice_ae_supported {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (P : Ω → ℝ → Prop) (b u : ℝ) (hbu : b ≤ u)
    (hP : ∀ᵐ x ∂μ, Antitone (P x))
    (hc : Measurable (fun x => parentClipCutoff (P x) b u)) (hm : MeasurableSet {q : Ω × ℝ | P q.1 q.2})
    (W : Ω → ℝ → ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioc b u),
      (∫ x, if t ≤ parentClipCutoff (P x) b u then W x t else 0 ∂μ) =
        ∫ x, if P x t then W x t else 0 ∂μ := by
  have hs : MeasurableSet {q : Ω × ℝ | q.2 ≤ parentClipCutoff (P q.1) b u} :=
    measurableSet_le measurable_snd (hc.comp measurable_fst)
  have hSee : MeasurableSet {q : Ω × ℝ | P q.1 q.2 ↔ q.2 ≤ parentClipCutoff (P q.1) b u} := by
    have he : {q : Ω × ℝ | P q.1 q.2 ↔ q.2 ≤ parentClipCutoff (P q.1) b u} =
        ({q : Ω × ℝ | P q.1 q.2} ∩ {q : Ω × ℝ | q.2 ≤ parentClipCutoff (P q.1) b u}) ∪
        ({q : Ω × ℝ | P q.1 q.2}ᶜ ∩ {q : Ω × ℝ | q.2 ≤ parentClipCutoff (P q.1) b u}ᶜ) := by
      ext q
      simp only [mem_setOf_eq,mem_inter_iff,mem_union,mem_compl_iff]
      by_cases h₁ : P q.1 q.2 <;> by_cases h₂ : q.2 ≤ parentClipCutoff (P q.1) b u <;> simp [h₁,h₂]
    rw [he]
    exact (hm.inter hs).union (hm.compl.inter hs.compl)
  have he := (Measure.ae_ae_comm (μ := μ) (ν := volume.restrict (Ioc b u)) hSee).1
    (hP.mono fun x hx => antitone_cutoff_pass_ae (P x) b u hbu hx)
  filter_upwards [he] with t ht
  apply integral_congr_ae
  filter_upwards [ht] with x hx
  by_cases h : P x t
  · rw [if_pos (hx.mp h),if_pos h]
  · rw [if_neg (fun h' => h (hx.mpr h')),if_neg h]

open scoped Classical in
/-- The cutoff and its underlying antitone pass test give identical
inner expectations for almost every relative time. -/
theorem cutoff_pass_slice_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (P : Ω → ℝ → Prop) (b u : ℝ) (hbu : b ≤ u)
    (hP : ∀ x, Antitone (P x)) (hm : MeasurableSet {q : Ω × ℝ | P q.1 q.2})
    (W : Ω → ℝ → ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioc b u),
      (∫ x, if t ≤ parentClipCutoff (P x) b u then W x t else 0 ∂μ) =
        ∫ x, if P x t then W x t else 0 ∂μ := by
  have hc : Measurable (fun x => parentClipCutoff (P x) b u) :=
    measurable_parent_clip_cutoff P b u hbu hP fun z =>
      (measurable_id.prodMk measurable_const) hm
  exact cutoff_pass_slice_ae_supported μ P b u hbu (Filter.Eventually.of_forall hP) hc hm W

end
end WindowMerge
