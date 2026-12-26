module
public import KSUrank
@[expose] public section

namespace U.Clock
open KS KSWarning
variable {V : Type} {E : V → V → Prop} {P : Finset V}

def dep (a : Clock E P) (v w : V) : Prop :=
  w ≠ v ∧ w ∉ P ∧ E (a.activator v) w

def forward [LinearOrder V] (a : Clock E P) (v : V) : Prop :=
  a.rank (a.activator v) = 0 ∨ a.rank v < a.rank (a.activator v) ∨
    (a.rank v = a.rank (a.activator v) ∧ v < a.activator v)

theorem forward_dep [LinearOrder V] (a : Clock E P) (sym : rev E = E)
    {v w : V} (hv : 0 < a.rank v) (fv : a.forward v) (d : a.dep v w) : a.forward w := by
  obtain ⟨_,_,np,s⟩ := a.step v hv
  obtain ⟨hw,lt⟩ := s w d.1 d.2.1 d.2.2
  by_cases z : a.rank (a.activator w) = 0
  · exact .inl z
  have hy := Nat.pos_of_ne_zero z
  have eq := a.reverse sym hw hy rfl
  have ne : a.activator v ≠ a.activator w := fun h => d.1 (a.inj hw hv h.symm)
  have e : E w (a.activator v) := by rw (occs := .pos [1]) [← sym]; exact d.2.2
  obtain ⟨_,_⟩ := (a.step _ hy).2.2.2 _ ne np (eq.symm ▸ e)
  unfold forward at fv
  exact .inr (.inl (by omega))

theorem predecessor (a : Clock E P) {v : V} (h : 1 < a.rank v) :
    ∃ w, a.dep v w ∧ a.rank w + 1 = a.rank v := by
  have hv : 0 < a.rank v := by omega
  obtain ⟨e,vp,np,s⟩ := a.step v hv
  by_contra! no
  let t := a.rank v - 2
  have m : msg (outside E P P) (t+1) (a.activator v) v := by
    intro w ne ew
    obtain ⟨hw,lt⟩ := s w ne ew.2.2 ew.1
    have n := no w ⟨ne,ew.2.2,ew.1⟩
    have le : a.rank w ≤ t := by unfold t; omega
    obtain ⟨x,ex,mx⟩ := (a.iff_msg w t).mp ⟨hw,le⟩
    refine ⟨x,?_,ex,mx⟩
    intro eq
    subst x
    cases k : t with
    | zero => rw [k] at mx; exact mx
    | succ j =>
      rw [k] at mx
      obtain ⟨i,_,ei,mi⟩ := mx v ne.symm ⟨e,np,vp⟩
      have b := ((a.iff_msg v j).mpr ⟨i,ei,mi⟩).2
      unfold t at k
      omega
  have b := ((a.iff_msg v (t+1)).mpr ⟨_,⟨e,np,vp⟩,m⟩).2
  unfold t at b
  omega

end U.Clock
