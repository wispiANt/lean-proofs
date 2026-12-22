module

public import EH26.FrameAnchors
public import Erdos838.Group

/-! Order tables with common symbols. The imported pivot checker
expects one occurrence of every label at every rank. Dummy copies of
common symbols are ordered by rank. Only the pivot copy carries data. -/

@[expose] public section
namespace EH26.Frame
open Lean.Grind Std Erdos838.Group
variable {G I : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    [OrderedAdd G] [LE I] [LT I] [LawfulOrderLT I] [IsLinearOrder I]
variable {A B : Type} {D : B → I → I → G}

structure Symbols (H : Anchors D) (common : A → G) : Prop where
  constants : ∀ a b, a ≠ b → ¬Comparable (common a) (common b)
  mixed : ∀ a b i j, H.Inside i → H.Inside j →
    Anchors.Alike (H.rep b i) (common a) (H.rep b j) (common a)
  repeated : H.Uniform

namespace Symbols
variable {H : Anchors D} {common : A → G}

noncomputable def size (H : Anchors D) (common : A → G) : A ⊕ B → I → G
  | .inl a, _ => common a
  | .inr b, i => H.rep b i

theorem labels (s : Symbols H common) {i j : I}
    (hi : H.Inside i) (hj : H.Inside j) (a b : A ⊕ B)
    (tie : Comparable (size H common a i) (size H common b j)) : a = b := by
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      by_cases e : a = b
      · rw [e]
      exact False.elim (s.constants a b e tie)
    | inr b => exact False.elim (H.common_gap (s.mixed a b) hj tie.symm)
  | inr a =>
    cases b with
    | inl b => exact False.elim (H.common_gap (s.mixed b a) hi tie)
    | inr b =>
      by_cases e : a = b
      · rw [e]
      exact False.elim (H.repeated_gap s.repeated hi hj (fun h => e (congrArg Prod.fst h)) tie)

omit [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] [LE I] [LawfulOrderLT I] [IsLinearOrder I] in
theorem uniform (s : Symbols H common) {i j i' j' : I}
    (hi : H.Inside i) (hj : H.Inside j) (hi' : H.Inside i') (hj' : H.Inside j')
    (ord : Anchors.SameOrder i j i' j') (a b : A ⊕ B) :
    Anchors.Alike (size H common a i) (size H common b j)
      (size H common a i') (size H common b j') := by
  cases a with
  | inl a =>
    cases b with
    | inl b => exact fun _ => ⟨Iff.rfl,Iff.rfl⟩
    | inr b => exact fun n => (s.mixed a b j j' hj hj' n).symm
  | inr a =>
    cases b with
    | inl b => exact s.mixed b a i i' hi hi'
    | inr b => exact s.repeated a b i j i' j' hi hj hi' hj' ord

/-- Compare magnitudes first and ranks only on a tie. -/
def Wins (x y : G) (ord : Ordering) := Tiny y x ∨ (Comparable y x ∧ ord = .gt)

noncomputable def above (H : Anchors D) (common : A → G) (p q : I)
    (a b : A ⊕ B) (ord : Ordering) : Bool := by
  classical
  let x := if ord = .gt then q else p
  let y := if ord = .lt then q else p
  exact decide (Wins (size H common a x) (size H common b y) ord)

theorem above_iff (s : Symbols H common) {p q i j : I} {m n : Nat}
    (hp : H.Inside p) (hq : H.Inside q) (pq : p < q)
    (hi : H.Inside i) (hj : H.Inside j) (ord : (m < n ↔ i < j) ∧ (n < m ↔ j < i))
    (a b : A ⊕ B) :
    above H common p q a b (rel m n) = true ↔
      Tiny (size H common b j) (size H common a i) ∨
      (Comparable (size H common b j) (size H common a i) ∧ n < m) := by
  let x := if rel m n = .gt then q else p
  let y := if rel m n = .lt then q else p
  have hx : H.Inside x := by unfold x; split <;> assumption
  have hy : H.Inside y := by unfold y; split <;> assumption
  have gt : rel m n = .gt ↔ n < m := by
    unfold rel
    split <;> simp <;> omega
  have e : Anchors.SameOrder y x j i := by
    unfold Anchors.SameOrder
    rw [← ord.1,← ord.2]
    rcases Nat.lt_trichotomy m n with lt | eq | ge
    · simp [x,y,rel,lt,pq,Preorder.not_gt_of_lt pq,Nat.not_lt_of_ge (Nat.le_of_lt lt)]
    · subst n
      simp [x,y,rel,Preorder.lt_irrefl]
    simp [x,y,rel,Nat.not_lt_of_ge (Nat.le_of_lt ge),Ne.symm (Nat.ne_of_lt ge),ge,pq,
      Preorder.not_gt_of_lt pq]
  have f := s.uniform hy hx hj hi e b a
  have r := s.uniform hj hi hy hx ⟨e.1.symm,e.2.symm⟩ b a
  simp only [above,decide_eq_true_eq]
  simp only [Wins]
  change Tiny (size H common b y) (size H common a x) ∨
    (Comparable (size H common b y) (size H common a x) ∧ rel m n = .gt) ↔ _
  rw [f.lt,Iff.intro f.same r.same,gt]

end Symbols
end EH26.Frame
