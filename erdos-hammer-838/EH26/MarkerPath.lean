module

public import EH26.MarkerCommon

/-! Slot addresses and the marker records read from a pruned tree.
One leaf is retained at the end of each final branch. We store
only offers actually encountered before this slot on this path. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
open EH25.Opt

variable {D : Type} (C : Calendar) (a : Copy)

/-- Address at entrance to slot s along the path to leaf x. -/
def Copy.addr (s x : Nat) : Leaves :=
  fun y => a.leaves y ∧ ∀ i < s, a.read C i y = a.read C i x

variable {C a} {s i x y t : Nat}

theorem self_addr (hx : a.leaves x) (C : Calendar) (s : Nat) : a.addr C s x x :=
  ⟨hx,fun _ _ => rfl⟩

theorem addr_zero (a : Copy) (C : Calendar) (x : Nat) : a.addr C 0 x = a.leaves := by
  funext y
  simp [Copy.addr]

theorem addr_same (hy : a.addr C s x y) : a.addr C s y = a.addr C s x := by
  funext z
  apply propext
  exact ⟨fun h => ⟨h.1,fun j hj => (h.2 j hj).trans (hy.2 j hj)⟩,
    fun h => ⟨h.1,fun j hj => (h.2 j hj).trans (hy.2 j hj).symm⟩⟩

theorem addr_earlier (hy : a.addr C s x y) (le : i ≤ s) : a.addr C i x y :=
  ⟨hy.1,fun j hj => hy.2 j (Nat.lt_of_lt_of_le hj le)⟩

theorem addr_read (hy : a.addr C s x y) (ht : C.slot t < s) :
    a.tree t y = a.tree t x := by
  have h := congrFun (hy.2 _ ht) t
  simpa only [Copy.read,if_true] using h

theorem addr_next (hy : a.addr C s x y) :
    a.child C s (a.addr C s x) (a.read C s y) = a.addr C (s+1) y := by
  rw [← addr_same hy]
  funext z
  apply propext
  constructor
  · rintro ⟨h,e⟩
    refine ⟨h.1,fun j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|l
    · exact e
    · exact h.2 j l
  · intro h
    exact ⟨addr_earlier h (by omega),h.2 s (by omega)⟩

theorem addr_passive (p : ¬a.Active C s (a.addr C s x)) (hx : a.leaves x) :
    a.addr C (s+1) x = a.addr C s x :=
  (addr_next (self_addr hx C s)).symm.trans (passive_child p (self_addr hx C s))

/-- Each leaf records the data encountered at entrances and at the
terminal, and the marker tables read from the observed triangles. -/
structure Path (D : Type) where
  datum : Nat → Nat → D
  offer : Nat → Moves

namespace Path
variable (P : Path D) (C : Calendar) (a : Copy) (S : System D)

def history (s x : Nat) : Moves :=
  fun t => if C.slot t < s ∧ 0 < a.tree t x then P.offer x t else blank t

def current (s x : Nat) : Moves :=
  fun t => if C.slot t = s ∧ 0 < a.tree t x then P.offer x t else blank t

structure Linked : Prop where
  shared : ∀ s, s ≤ C.slots → ∀ x, a.leaves x → ∀ y, a.addr C s x y →
    P.datum s y = P.datum s x
  member : ∀ s < C.slots, ∀ x, a.leaves x → S.member s (P.datum s x) (P.datum (s+1) x)
  common : ∀ s < C.slots, ∀ x, a.leaves x → ∀ y, a.addr C s x y →
    P.current C a s y = P.current C a s x

variable {P C a S}

theorem Linked.history_eq (h : P.Linked C a S) (hs : s ≤ C.slots)
    (hx : a.leaves x) (hy : a.addr C s x y) :
    P.history C a s y = P.history C a s x := by
  funext t
  by_cases ht : C.slot t < s
  · have e := congrFun (h.common _ (Nat.lt_of_lt_of_le ht hs) _ hx _
      (addr_earlier hy (Nat.le_of_lt ht))) t
    simpa only [current,history,ht,if_true,true_and] using e
  · simp [history,ht]

theorem record (P : Path D) (C : Calendar) (a : Copy) (s x : Nat) :
    patch C s (P.history C a s x) (P.current C a s x) = P.history C a (s+1) x := by
  funext t
  unfold patch history current
  split <;> split <;> split <;> first | rfl | omega

theorem Linked.record_eq (h : P.Linked C a S) (hs : s < C.slots)
    (hx : a.leaves x) (hy : a.addr C s x y) :
    patch C s (P.history C a s x) (P.current C a s x) = P.history C a (s+1) y := by
  rw [← h.history_eq (Nat.le_of_lt hs) hx hy,← h.common s hs x hx y hy, record]

theorem passive_history (P : Path D) (p : ¬a.Active C s (a.addr C s x)) (hx : a.leaves x) :
    P.history C a (s+1) x = P.history C a s x := by
  funext t
  have off : C.slot t = s → ¬0 < a.tree t x :=
    fun e pos => p ⟨x,self_addr hx C s,t,e,pos⟩
  unfold history
  split <;> split <;> first | rfl | omega

end Path

end EH26.Geo.Words.Game.Marker
