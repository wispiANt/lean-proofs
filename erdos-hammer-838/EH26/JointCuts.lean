module

public import EH26.JointGap

/-! The strict lower and upper tests, with hypotheses split by direction.
The original count, with or without the empty subset, has exactly the
two cuts used in the search. This equality needs no convergence input. -/

@[expose] public section
namespace EH26.Joint
open EH26.Geo.Words.Game EH26.Tail EH26.Original EH26.Cofinal

theorem nonempty_eq : Geo.cuts (normalized Geo.RealPlane.rawF) = Geo.tests := by
  rw [show Geo.RealPlane.rawF = Geo.f from funext Geo.RealPlane.rawF_eq]
  exact Alt.close_tests (fun _ p => (comparison p).map
    (fun _ h => ⟨h.1,Rat.le_of_lt h.2⟩))

theorem including_eq : Geo.cuts (normalized includingEmpty) = Geo.tests := by
  have e : Geo.cuts (normalized Geo.f) = Geo.cuts (normalized includingEmpty) :=
    Alt.close_tests (fun _ p => (negligible p).map
      (fun _ h => ⟨h.1,Rat.le_of_lt h.2⟩))
  rw [← e,← nonempty_eq,show Geo.RealPlane.rawF = Geo.f from funext Geo.RealPlane.rawF_eq]

variable {x y : Rat} {t : Test}

theorem either_cut (lt : x < y) :
    Geo.tests.belowSup x ∨ Geo.tests.aboveInf y := by
  by_cases a : Geo.tests.belowSup x
  · exact .inl a
  have m := Tail.half (x+y)
  refine .inr ⟨(x+y)/2,by grind,fun N => ?_⟩
  apply Classical.byContradiction
  intro no
  refine a ⟨(x+y)/2,by grind,fun i => ⟨max i N,by omega,?_⟩⟩
  exact Rat.le_of_lt (Rat.not_le.mp (fun q => no ⟨_,by omega,q⟩))

theorem detect (h : Geo.tests.belowSup x) : ∃ n, low x n = true := by
  apply Classical.byContradiction
  intro no
  obtain ⟨w,lt,b⟩ := h
  let z := (x+w)/2
  have e := Tail.half (x+w)
  have u : x < z ∧ z < w := by unfold z; grind
  have g : Geo.tests.belowSup z := ⟨w,u.2,b⟩
  obtain ⟨p,f⟩ := full u.1 (Geo.halfBound z g) no
  obtain ⟨v,small,c⟩ := (full_bound p f).tight
  have := c.sound z g
  grind

end EH26.Joint
