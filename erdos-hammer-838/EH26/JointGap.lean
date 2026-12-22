module

public import EH26.JointLow

/-! No geometric extraction or positive soundness hypothesis is used
to terminate the two-threshold search. -/

@[expose] public section
namespace EH26.Joint
open EH25.Opt Erdos838.Core EH26.Cofinal EH26.Tail

variable {test : Test} {x y : Rat}

def trial (t : Test) (x y : Rat) (n : Nat) := probe t y n || low x n

theorem gap (a : Access test) (lt : x < y) : ∃ n, trial test x y n = true := by
  by_cases h : 1/2 < y
  · exact ⟨0,by simp [trial,probe,h]⟩
  by_cases f : ∃ n, low x n = true
  · obtain ⟨n,v⟩ := f
    exact ⟨n,by simp [trial,v]⟩
  have e := Tail.half (x+y)
  let z := (x+y)/2
  have hz : x < z ∧ z < y := by unfold z; grind
  obtain ⟨p,b⟩ := full hz.1 (by grind) f
  obtain ⟨n,t⟩ := (probeCode_iff test y).mp (a y (by grind) ⟨z,p,hz.2,b⟩)
  exact ⟨n,by simp [trial,probe,t]⟩

def find (test : Test) (a : Access test) (x y : Rat) (lt : x < y) :
    {n // trial test x y n = true} :=
  Side.scan (trial test x y) (gap a lt) 0 (Nat.zero_le _)

def right (test : Test) (a : Access test) (x y : Rat) (lt : x < y) :=
  probe test y (find test a x y lt).val

theorem right_true {a : Access test} {lt : x < y}
    (h : right test a x y lt = true) : ∃ n, probe test y n = true := ⟨_,h⟩

theorem right_false {a : Access test} {lt : x < y}
    (h : ¬ right test a x y lt = true) : ∃ n, low x n = true :=
  ⟨_,(Bool.or_eq_true _ _ |>.mp (find test a x y lt).property).resolve_left h⟩

theorem low_sound (h : Lift) (v : ∃ n, low x n = true) :
    ∀ z, Geo.tests.aboveInf z → x ≤ z := by
  obtain ⟨n,w⟩ := v
  obtain ⟨b,lt,p⟩ := floor h w
  exact fun z hz => Rat.le_trans (Rat.le_of_lt lt) (p z hz)

theorem high_sound (s : Sound test) (v : ∃ n, probe test y n = true) :
    ∀ z, Geo.tests.belowSup z → z ≤ y := by
  obtain ⟨n,w⟩ := v
  obtain ⟨b,lt,p⟩ := margin s w
  exact fun z hz => Rat.le_trans (p z hz) (Rat.le_of_lt lt)

end EH26.Joint
