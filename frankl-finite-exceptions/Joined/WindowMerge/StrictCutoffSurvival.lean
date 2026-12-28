module

public import Mathlib.Data.Finset.Max
public import Joined.WindowMerge.RankedScoreCap

@[expose] public section

open Set Finset

namespace WindowMerge

noncomputable section

/-- For an antitone pass test, strict survival at an interior time
is equivalent to a pass at some strictly later time of the clip. -/
theorem strict_clip_cutoff_pass (P : ℝ → Prop) (b u s : ℝ) (hs : s ∈ Icc b u) :
    s < parentClipCutoff P b u ↔ ∃ z ∈ Icc b u, s < z ∧ P z := by
  let S := {b} ∪ {z | z ∈ Icc b u ∧ P z}
  have hS : BddAbove S := ⟨u,fun z hz => hz.elim (fun h => (mem_singleton_iff.mp h).le.trans
    (hs.1.trans hs.2)) (fun h => h.1.2)⟩
  have he : S.Nonempty := ⟨b,Or.inl rfl⟩
  rw [parentClipCutoff,lt_csSup_iff hS he]
  constructor
  · rintro ⟨z,hz,hlt⟩
    rcases hz with hz | ⟨hz,hP⟩
    · exact False.elim ((not_lt_of_ge hs.1) (mem_singleton_iff.mp hz ▸ hlt))
    · exact ⟨z,hz,hlt,hP⟩
  · rintro ⟨z,hz,hlt,hP⟩
    exact ⟨z,Or.inr ⟨hz,hP⟩,hlt⟩

/-- The strict path at a time just after s equals the weak path at s
if no new mark lies between them. Such a right neighborhood exists
for any finite set of marks. -/
theorem finite_strict_weak_cutoff {I : Type*} [Fintype I]
    (time : I → ℝ) (F : Finset I → Prop) (b u s : ℝ) (hs : s ∈ Ico b u)
    (hF : Antitone (fun x => F (univ.filter (fun i => time i < x)))) :
    s < parentClipCutoff (fun x => F (univ.filter (fun i => time i < x))) b u ↔
      F (univ.filter (fun i => time i ≤ s)) := by
  classical
  let T := (Finset.univ.image time).filter (fun x => s < x)
  have hnear : ∀ y, s < y → ∃ z ∈ Icc b u, s < z ∧ z < y ∧
      univ.filter (fun i => time i < z) = univ.filter (fun i => time i ≤ s) := by
    intro y hy
    let m := if H : T.Nonempty then min (min y u) (T.min' H) else min y u
    have hsm : s < m := by
      dsimp only [m]
      split
      · rename_i H
        exact lt_min (lt_min hy hs.2) (mem_filter.mp (Finset.min'_mem T H)).2
      · exact lt_min hy hs.2
    obtain ⟨z,hsz,hzm⟩ := exists_between hsm
    have hm : m ≤ min y u := by
      dsimp only [m]
      split
      · exact min_le_left _ _
      · exact le_rfl
    have hzy := hzm.trans_le (hm.trans (min_le_left _ _))
    have hzu := hzm.trans_le (hm.trans (min_le_right _ _))
    refine ⟨z,⟨hs.1.trans hsz.le,hzu.le⟩,hsz,hzy,?_⟩
    ext i
    simp only [mem_filter,Finset.mem_univ,true_and]
    refine ⟨?_,fun h => h.trans_lt hsz⟩
    intro hiz
    by_contra hh
    have hi : time i ∈ T := mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,lt_of_not_ge hh⟩
    have hT : T.Nonempty := ⟨_,hi⟩
    have hmi : m ≤ time i := by
      simp only [m,dif_pos hT]
      exact (min_le_right _ _).trans (Finset.min'_le T _ hi)
    exact (not_lt_of_ge hmi) (hiz.trans hzm)
  rw [strict_clip_cutoff_pass _ b u s ⟨hs.1,hs.2.le⟩]
  constructor
  · rintro ⟨y,_,hy,hPy⟩
    obtain ⟨z,_,_,hzy,hz⟩ := hnear y hy
    rw [← hz]
    exact hF hzy.le hPy
  · intro h
    obtain ⟨z,hzu,hsz,_,hz⟩ := hnear u hs.2
    exact ⟨z,hzu,hsz,hz.symm ▸ h⟩

end
end WindowMerge
