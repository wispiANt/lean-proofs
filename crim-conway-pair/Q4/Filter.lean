module

public import Q4.Language
public import Q4.Zeros

@[expose] public section

namespace Crim.Bridge
open FA FA.Data

/-- A verified independent, absorbing language determines all zeros by
well-founded induction. Its terminal bit selects the convention. -/
theorem fixed (X : Lang) (t : Nat) (validX : ∀ w, X w → Valid w)
    (base : X [] ↔ t = 0) (step : ∀ w, Live w → (X w ↔ ¬ Pre X w))
    (w : Word) (v : Valid w) : X w ↔ grundy t (rows w) = 0 := by
  rcases v with rfl|l
  · simpa [rows] using base
  rw [step w l,zero_iff _ (live_ne l)]
  apply not_congr
  constructor
  · intro p
    obtain ⟨_,u,c,h⟩ := pre.mp p
    exact ⟨_,option l c,(fixed X t validX base step u (validX u h)).mp h⟩
  rintro ⟨q,m,z⟩
  obtain ⟨u,v,c,rfl⟩ := options l m
  exact introPre l c ((fixed X t validX base step u v).mpr z)
termination_by w.length
decreasing_by all_goals exact shorter c

theorem valEq {w} : valid w ↔ Valid w := by
  change union live eps w ↔ _
  rw [liveEq,epsEq]
  exact or_comm

theorem normalEq {w} (v : Valid w) : normal w ↔ P w := by
  rw [show P w ↔ grundy 0 (rows w) = 0 from (normal_zero _).symm]
  apply fixed _ _ _ _ _ _ v
  · exact fun _ h => valEq.mp h.1
  · exact iff_of_true ⟨valEq.mpr (.inl rfl),rfl⟩ rfl
  intro u l
  exact ⟨fun x p => normalSound u ⟨x,p⟩,fun p =>
    Classical.byContradiction fun e => normalComplete u ⟨⟨valEq.mpr (.inr l),p⟩,e⟩⟩

theorem misereLive {w} (p : misere w) : Live w := liveEq ▸ (show live w from p.1)

theorem misereEq {w} (v : Valid w) : misere w ↔ grundy 1 (rows w) = 0 := by
  apply fixed _ _ _ _ _ _ v
  · exact fun _ h => .inr (misereLive h)
  · constructor
    · intro h; obtain ⟨_,e⟩ := misereLive h; contradiction
    intro h; contradiction
  intro u l
  have lu : live u := liveEq.symm ▸ l
  exact ⟨fun x p => misereSound u ⟨x,p⟩,fun p =>
    Classical.byContradiction fun e => misereComplete u ⟨⟨lu,p⟩,e⟩⟩

theorem mEven {w} (h : misere w) : w.length % 2 = 0 :=
  Classical.byContradiction fun e => misereEven w ⟨h,oddEq.mpr ⟨misereLive h,e⟩⟩

theorem filter {w} : C w ↔ S w ∧ misere w := by
  rw [← ec,← es]
  constructor
  · intro p
    exact ⟨es.symm ▸ subC (ec ▸ p),Classical.byContradiction fun e => filterIn w ⟨p,e⟩⟩
  exact fun h => Classical.byContradiction fun e => filterOut w ⟨h,e⟩

theorem sWin {w} (h : S w) : ¬ P w := by
  have l := (sEven h).1
  rw [← es] at h
  have p : pnormal w := Classical.byContradiction fun e => nonzero w ⟨h,e⟩
  exact fun z => normalSound w ⟨(normalEq (.inr l)).mpr z,p⟩
