module

public import EH26.Group58
public import EH26.Pivot57

/-! The anchored order table for a homogeneous block array. Common labels
are live only at the pivot. On live occurrences the rank tie-break in the
verifier disappears, even for two occurrences of one repeated label. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Describe60
open Std Lean.Grind Sweep Sweep.Flags Erdos838.Group Trajectory Joint55 Group54 Linear
variable {G A B : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G]
    [IsLinearOrder G] [OrderedAdd G]
    {D : B → Index → Index → G} {H : Anchors D} {k : A → G}

def Live (pivot : Nat) : A ⊕ B → Nat → Prop
  | .inl _, i => i = pivot
  | .inr _, _ => True

structure Table (H : Anchors D) (k : A → G) where
  symbols : Symbols H k
  p : Index
  q : Index
  left : H.Inside p
  right : H.Inside q
  lt : p < q

omit [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem exists_table (s : Symbols H k) : Nonempty (Table H k) := by
  obtain ⟨p,a,b⟩ := H.dense _ _ H.room
  obtain ⟨q,c,d⟩ := H.dense _ _ b
  exact ⟨s,p,q,⟨a,b⟩,⟨Preorder.lt_trans a c,d⟩,c⟩

namespace Table
variable (t : Table H k) {I : Type} (d : Directions I)

def order : Pivot.OrderTable (A ⊕ B) := fun _ => Symbols.above H k t.p t.q

theorem checks (n : Nat) : OrderChecks (Pivot.reader d t.order) n :=
  t.symbols.orders t.left t.right t.lt (fun x => (d.sign x).getD false) n

theorem live_iff {a b : A ⊕ B} {i j : Index} {m n pivot : Nat}
    (hi : H.Inside i) (hj : H.Inside j)
    (ord : (m < n ↔ i < j) ∧ (n < m ↔ j < i))
    (ha : Live pivot a m) (hb : Live pivot b n) (side : Bool) :
    (Pivot.reader d t.order).beats side (a,m) (b,n) = true ↔
      Tiny (Symbols.size H k b j) (Symbols.size H k a i) := by
  refine (t.symbols.above_iff t.left t.right t.lt hi hj ord a b).trans ?_
  refine ⟨fun h => h.elim id ?_,Or.inl⟩
  rintro ⟨tie,lt⟩
  have eq := t.symbols.labels hj hi b a tie
  subst b
  cases a with
  | inl => simp only [Live] at ha hb; omega
  | inr x =>
    exact False.elim (H.repeated_gap t.symbols.repeated hj hi
      (fun e => Preorder.ne_of_lt (ord.2.mp lt) (congrArg Prod.snd e)) tie)

end Table

end EH26.Frame.Describe60
