module

public import EH26.FrameGap
public import EH26.WordShapes

/-! Supply with the pure-field projection. The target
bounds are on subword length, with no bound on the ambient selection. -/

@[expose] public section
namespace EH26.Frame.Word46
open Std EH26.Sweep.Scalar EH26.Trajectory EH26.Sweep.Scalar.Field.Uni Gap45 Cells
variable {C F : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [Lean.Grind.OrderedRing F]

/-- Place global conditions at the empty word, one-column conditions
at singletons and the growth tests at ordered pairs of the same color. -/
def frameTargets [DecidableEq C] (base : List Sentence)
    (column growth : C → List Sentence) : List C → List Sentence
  | [] => base
  | [a] => column a
  | [a,b] => if a = b then growth a else []
  | _ => []

/-- Inputs at one coordinate. The paper imposes fixed domain, single
column and ordered pair constraints, so k = 2 suffices for that layout. -/
structure Local (d : Data C F) (A : Nat → F → Prop) (n : Nat) (xs : List F) : Prop where
  fields : Fields d A n xs
  laterBase : ∀ a, A (n+1) a → d.Lq a
  bounded : ∃ k, Bounded d k
  paint : Index.painted d.color
  colors : ∀ a, a ∈ d.colors
  after : ∃ J : Window, ∀ i, d.q i → i ≤ J.a
  between : ∃ J : Window, (∀ i, d.p i → i ≤ J.a) ∧ ∀ i, J.In i → d.q i
  nested : ∀ x, d.Lp x → d.Lq x
  supportP : Supported d d.p d.Lp
  supportQ : Supported d d.q d.Lq
  bounds : -1 < d.y ∧ d.y < 1
  targets : ∀ ys, Increasing ys → d.Target ys d.y d.later
  indiscernible : d.Indiscernible
  minimal : d.Minimal

variable {d : Data C F} {A : Nat → F → Prop} {n : Nat} {xs : List F}

theorem reviewed (iv : P.IVT F) (h : Local d A n xs) : Reviewed d := by
  obtain ⟨k,b⟩ := h.bounded
  have one : d.Lq 1 := by
    simpa [ops,Lean.Grind.Ring.intCast_one] using h.fields.newer.int 1
  have neg : d.Lq (-1) := by
    simpa [ops,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_one]
      using h.fields.newer.int (-1)
  exact ⟨h.paint,h.colors,h.after,h.between,h.nested,h.supportP,h.supportQ,⟨neg,one⟩,
    h.bounds,fun a ys _ => h.fields.roots h.laterBase h.nested a ys,h.targets,
    h.indiscernible,⟨_,correct iv h.colors b⟩,h.minimal⟩

def Sequence (C : Type) (A : Nat → F → Prop) : Nat → List F → Prop
  | _, [] => True
  | i, x::ys => (∃ d : Data C F, d.y = x ∧ Local d A i ys) ∧ Sequence C A (i+1) ys

theorem force (iv : P.IVT F) (inc : ∀ i a, A i a → A (i+1) a)
    (h : Sequence C A n xs) :
    ∃ bs, bs.length = xs.length ∧ (∀ b ∈ bs, Fiber.Available A (n+xs.length) b) ∧
      Inside bs xs ∧ OpenStack bs ∧ Forces (Fiber.language A) n xs bs := by
  apply Gap45.stack (C:=C) iv inc
  induction xs generalizing n with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨⟨d,rfl,v⟩,tail⟩ := h
    exact ⟨⟨d,rfl,reviewed iv v,v.fields⟩,ih tail⟩

end EH26.Frame.Word46
