module

public import EH26.MarkerExterior

/-! For every use of an exterior vertex, its branch separated by
the earlier of the two observations, even when the marker under
test is itself the older passed sibling. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
variable {k : Nat} {H : Schedule k} {B : Blocks H} {F : Cells}

def Outside (B : Blocks H) (i j x y : Nat) :=
  i < H.slots ∧ j < H.slots ∧
  B.block (min i j+1) x ≠ B.block (min i j+1) y

variable {i j l x y z : Nat}

theorem Outside.symm (h : Outside B i j x y) : Outside B j i y x := by
  unfold Outside
  rw [Nat.min_comm]
  exact ⟨h.2.1,h.1,h.2.2.symm⟩

theorem Blocks.Fork.outside (h : B.Fork i x y) : Outside B i i x y := by
  rw [Outside,Nat.min_self]
  exact ⟨h.1,h.1,h.2.2⟩

theorem Blocks.Triple.outside (h : B.Triple x y z i j l)
    (xy : x < y) (yz : y < z) (hz : z ≤ B.last) :
    Outside B i j x y ∧ Outside B i l x z ∧ Outside B j l y z := by
  cases h with
  | three a b =>
    refine ⟨a.outside,?_,b.outside⟩
    rw [Outside,Nat.min_self]
    have hy := Nat.le_trans (Nat.le_of_lt yz) hz
    have lo := B.order _ (Nat.succ_le_of_lt a.1) x y (Nat.le_of_lt xy) hy
    have hi := B.order _ (Nat.succ_le_of_lt b.1) y z (Nat.le_of_lt yz) hz
    exact ⟨a.1,a.1,fun eq => a.2.2 (Nat.le_antisymm lo (Nat.le_trans hi (Nat.le_of_eq eq.symm)))⟩
  | left st a e b =>
    refine ⟨?_,?_,b.outside⟩
    · rw [Outside,Nat.min_eq_left (Nat.le_of_lt st)]
      exact ⟨a.1,b.1,a.2.2⟩
    · rw [Outside,Nat.min_eq_left (Nat.le_of_lt st),← e]
      exact ⟨a.1,b.1,a.2.2⟩
  | right st a e b =>
    refine ⟨b.outside,?_,?_⟩
    · rw [Outside,Nat.min_eq_right (Nat.le_of_lt st),e]
      exact ⟨b.1,a.1,a.2.2⟩
    · rw [Outside,Nat.min_eq_right (Nat.le_of_lt st)]
      exact ⟨b.1,a.1,a.2.2⟩

structure Exposed (F : Cells) (B : Blocks H) (ext : Nat → Nat → Exterior) : Prop where
  faces : ∀ i j x y, x ≤ B.last → y ≤ B.last → Outside B i j x y →
    F.marker B j y ∈ (ext i x).faces
  ends : ∀ i x y, x ≤ B.last → y ≤ B.last → Outside B i i x y →
    (F.point y,F.band y) ∈ (ext i x).ends

theorem Exposed.clear {ext : Nat → Nat → Exterior} (h : Exposed F B ext)
    (ok : ∀ i < H.slots, ∀ x ≤ B.last, (ext i x).Safe (F.marker B i x)) : F.Clear B := by
  constructor
  · intro x y xy hy i a
    have hx := Nat.le_trans (Nat.le_of_lt xy) hy
    exact ⟨(ok _ a.1 _ hx).vertical (h.faces _ _ _ _ hx hy a.outside),
      (ok _ a.1 _ hy).vertical (h.faces _ _ _ _ hy hx a.outside.symm)⟩
  · intro x y z xy yz hz i j l t
    obtain ⟨u,v,w⟩ := t.outside xy yz hz
    have hy := Nat.le_trans (Nat.le_of_lt yz) hz
    have hx := Nat.le_trans (Nat.le_of_lt xy) hy
    exact ⟨(ok i u.1 _ hx).through (h.faces _ _ _ _ hx hy u) (h.faces _ _ _ _ hx hz v),
      (ok j w.1 _ hy).through (h.faces _ _ _ _ hy hx u.symm) (h.faces _ _ _ _ hy hz w),
      (ok l w.2.1 _ hz).through (h.faces _ _ _ _ hz hx v.symm) (h.faces _ _ _ _ hz hy w.symm)⟩
  · intro x y xy hy i a
    have hx := Nat.le_trans (Nat.le_of_lt xy) hy
    exact ⟨(ok _ a.1 _ hx).boundary (h.ends _ _ _ hx hy a.outside),
      (ok _ a.1 _ hy).boundary (h.ends _ _ _ hy hx a.outside.symm)⟩

end EH26.Geo.Words.Game.Marker
