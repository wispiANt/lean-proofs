module

public import EH26.CellsRelabel

/-! Transport of recursive tests between the same discrete types.
The existential choice of a simultaneous table and the universal
passive clause both commute with relabeling. -/

@[expose] public section
namespace EH26.Cells
open Geo.Words.Game Geo.Words.Game.Marker

structure Same (a b : Copy) : Prop where
  code : a.code = b.code
  group : a.group = b.group
  pattern : Pattern a.code.last a.tree b.tree

variable {a b : Copy} {C : Calendar} {s : Nat} {L : Leaves} {M N : Moves}

theorem Same.symm (h : Same a b) : Same b a :=
  ⟨h.code.symm,h.group.symm,by rw [← h.code]; exact h.pattern.symm⟩

theorem Same.leaf (h : Same a b) (i) : a.leaves i ↔ b.leaves i := by
  unfold Copy.leaves; rw [h.code]

theorem Same.active (h : Same a b) (u : ∀ i, L i → a.leaves i)
    (p : a.Active C s L) : b.Active C s L := by
  obtain ⟨i,l,t,e,v⟩ := p
  exact ⟨i,l,t,e,(h.pattern.pos _ _ (u i l)).mp v⟩

theorem Same.read (h : Same a b) (C : Calendar) (s i j : Nat)
    (hi : a.leaves i) (hj : a.leaves j) :
    a.read C s i = a.read C s j ↔ b.read C s i = b.read C s j := by
  rw [funext_iff,funext_iff]
  apply forall_congr'
  intro t
  by_cases e : C.slot t = s
  · simp only [Copy.read,e,if_true]
    exact h.pattern.eq _ _ _ hi hj
  · simp [Copy.read,e]

theorem Same.child (h : Same a b) (C : Calendar) (s : Nat) (u : ∀ i, L i → a.leaves i)
    {i : Nat} (hi : L i) :
    a.child C s L (a.read C s i) = b.child C s L (b.read C s i) := by
  funext j
  apply propext
  by_cases e : L j
  · exact and_congr Iff.rfl (h.read C s j i (u j e) (u i hi))
  · simp [Copy.child,e]

theorem Same.addr (h : Same a b) (C : Calendar) (s i : Nat) (hi : a.leaves i) :
    a.addr C s i = b.addr C s i := by
  funext j
  apply propext
  rw [Copy.addr,Copy.addr,← h.leaf]
  by_cases hj : a.leaves j
  · exact and_congr Iff.rfl (forall_congr' fun r => forall_congr' fun _ => h.read C r j i hj hi)
  · simp [hj]

theorem Same.take (h : Same a b) {D : Type} {S : System D} {f : Nat} {d : D}
    (u : ∀ i, L i → a.leaves i) (m : Aligned a.code.last a.tree b.tree M N)
    (q : Q C S a f s L M d) : Q C S b f s L N d := by
  induction f generalizing s L M N d with
  | zero =>
    rw [Q] at q ⊢
    intro i hi
    rw [← h.group,← h.code]
    exact h.pattern.legal m (u i hi) (q i hi)
  | succ f ih =>
    rw [Q] at q ⊢
    constructor
    · intro active
      have p := h.symm.active (fun i hi => (h.leaf i).mp (u i hi)) active
      obtain ⟨v,hv⟩ := q.1 p
      obtain ⟨w,hw⟩ := h.pattern.align v
      refine ⟨w,fun i hi => ?_⟩
      obtain ⟨e,he,t⟩ := hv i hi
      rw [← h.child C s u hi]
      refine ⟨_,he,ih (fun j z => u j z.1) ?_ t⟩
      intro t i hi
      unfold patch
      split
      · exact hw _ _ hi
      · exact m _ _ hi
    · exact fun p e he => ih u m (q.2 (fun r => p (h.active u r)) e he)

theorem Same.q (h : Same a b) {D : Type} (S : System D) (C : Calendar) (f s : Nat) (d : D)
    (u : ∀ i, L i → a.leaves i) (m : Aligned a.code.last a.tree b.tree M N) :
    Q C S a f s L M d ↔ Q C S b f s L N d :=
  ⟨h.take u m,h.symm.take (fun i hi => (h.leaf i).mp (u i hi))
    (by rw [← h.code]; exact m.symm)⟩

end EH26.Cells
