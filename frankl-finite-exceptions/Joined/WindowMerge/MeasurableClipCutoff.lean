module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Joined.WindowMerge.StrictCutoffSurvival

@[expose] public section

open MeasureTheory Set

namespace WindowMerge

noncomputable section

theorem parent_clip_cutoff_mem (P : ℝ → Prop) (b u : ℝ) (hbu : b ≤ u) :
    parentClipCutoff P b u ∈ Icc b u := by
  let S := {b} ∪ {z | z ∈ Icc b u ∧ P z}
  have htop : ∀ z ∈ S, z ≤ u := by
    rintro z (hz | hz)
    · exact (mem_singleton_iff.mp hz).le.trans hbu
    · exact hz.1.2
  have hbot : b ∈ S := Or.inl rfl
  exact ⟨le_csSup ⟨u,htop⟩ hbot,csSup_le ⟨b,hbot⟩ htop⟩

/-- A clipped cutoff is measurable if the pass tests are measurable
at each deterministic point. Only rational points enter the proof. -/
theorem measurable_parent_clip_cutoff {Ω : Type*} [MeasurableSpace Ω]
    (P : Ω → ℝ → Prop) (b u : ℝ) (hbu : b ≤ u)
    (hP : ∀ ω, Antitone (P ω)) (hm : ∀ z, MeasurableSet {ω | P ω z}) :
    Measurable (fun ω => parentClipCutoff (P ω) b u) := by
  apply measurable_of_Ioi
  intro s
  by_cases hb : s < b
  · have he : (fun ω => parentClipCutoff (P ω) b u) ⁻¹' Ioi s = univ := by
      ext ω
      exact iff_true_intro (hb.trans_le (parent_clip_cutoff_mem (P ω) b u hbu).1)
    rw [he]
    exact MeasurableSet.univ
  by_cases hs : s ≤ u
  · have he : (fun ω => parentClipCutoff (P ω) b u) ⁻¹' Ioi s =
        ⋃ q : {r : ℚ // s < (r:ℝ) ∧ (r:ℝ) ≤ u}, {ω | P ω q.val} := by
        ext ω
        rw [mem_iUnion]
        change s < parentClipCutoff (P ω) b u ↔ _
        rw [strict_clip_cutoff_pass (P ω) b u s ⟨le_of_not_gt hb,hs⟩]
        constructor
        · rintro ⟨z,hz,hsz,hpz⟩
          obtain ⟨q,hsq,hqz⟩ := exists_rat_btwn hsz
          exact ⟨⟨q,hsq,hqz.le.trans hz.2⟩,hP ω hqz.le hpz⟩
        · rintro ⟨q,hq⟩
          exact ⟨q.val,⟨(le_of_not_gt hb).trans q.2.1.le,q.2.2⟩,q.2.1,hq⟩
    rw [he]
    exact MeasurableSet.iUnion fun q => hm q.val
  · have he : (fun ω => parentClipCutoff (P ω) b u) ⁻¹' Ioi s = ∅ := by
      ext ω
      exact iff_false_intro (fun h => hs ((show s < parentClipCutoff (P ω) b u from h).le.trans
        (parent_clip_cutoff_mem (P ω) b u hbu).2))
    rw [he]
    exact MeasurableSet.empty

/-- A bounded antitone test and the survival event of its clipped
cutoff agree for almost every time. The only possible
disagreement inside the clip is the cutoff point itself. -/
theorem antitone_cutoff_pass_ae (P : ℝ → Prop) (b u : ℝ) (hbu : b ≤ u)
    (hP : Antitone P) :
    ∀ᵐ s ∂volume.restrict (Ioc b u), (P s ↔ s ≤ parentClipCutoff P b u) := by
  let X := parentClipCutoff P b u
  have hS : BddAbove ({b} ∪ {z | z ∈ Icc b u ∧ P z}) := by
    refine ⟨u,?_⟩
    rintro z (hz | hz)
    · exact (mem_singleton_iff.mp hz).le.trans hbu
    · exact hz.1.2
  have hnull : ∀ᵐ s ∂volume.restrict (Ioc b u), s ≠ X := by
    rw [ae_iff]
    simp only [not_not,ofPred_eq_eq_singleton]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (Real.volume_singleton.le)) bot_le
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hnull] with s hs hne
  have hsc : s ∈ Icc b u := ⟨hs.1.le,hs.2⟩
  constructor
  · intro hps
    exact le_csSup hS (Or.inr ⟨hsc,hps⟩)
  · intro hx
    have hlt : s < X := lt_of_le_of_ne hx hne
    obtain ⟨z,_,hsz,hpz⟩ := (strict_clip_cutoff_pass P b u s hsc).mp hlt
    exact hP hsz.le hpz

end
end WindowMerge
