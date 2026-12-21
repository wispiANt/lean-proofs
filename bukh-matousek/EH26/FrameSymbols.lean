module

public import EH26.FrameAnchors

@[expose] public section

/-! Order tables with common symbols. The imported pivot checker
expects one occurrence of every label at every rank. Dummy copies of
common symbols are ordered by rank. Only the pivot copy carries data. -/
namespace EH26.Frame
open Lean.Grind Std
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

end Symbols
end EH26.Frame
