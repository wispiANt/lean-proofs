module

public import EH26.Place49Cuts

/-! Simultaneous placement in an arbitrary prescribed range.
For every legal incoming cell exhibit an interior gap in the range that
separates its supports from the current ones. The incoming cell forces
all ordered-field assertions over that cut. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Place49
open Std Trajectory Gap45 Min47 Cell48 Cells EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Lean.Grind.Preorder (lt_trans)
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {C : Type} (M : Model C) (J : Window)

structure Arrangement where
  plan : Plan M.r.color J
  template : Support
  formula : Sentence
  rename : Option Index → Auto M.r.color
  bands : Option Index → List (Band M.F)
  copy : ∀ k, CopyAt M (plan.block k) (image (rename k).toFun template) formula (bands k)

theorem arrange (h : Minimal M) : Nonempty (Arrangement M J) := by
  obtain ⟨P⟩ := plan M.good.paint J
  obtain ⟨cuts,_,room,start⟩ := chain J
  have stack := force M h cuts (fun n => (room n).nested) (fun n _ => room n)
  obtain ⟨s,p,_,_,_,_,_,r⟩ := reserve M cuts stack start
  obtain ⟨σ,a⟩ := Classical.axiomOfChoice (fun i => r (P.block i) [])
  obtain ⟨bs,b⟩ := Classical.axiomOfChoice a
  exact ⟨P,s,p,σ,bs,fun i => (b i).2.2⟩

def Incoming (i : Index) : Option Index → Prop
  | none => True
  | some j => j < i

namespace Arrangement
variable {M J} (A : Arrangement M J)

def support (k : Option Index) := image (A.rename k).toFun A.template

theorem here (k : Option Index) (i : Index) (m : i ∈ positions (A.support k)) :
    (A.plan.block k).In i := (A.copy k).localRows i m

theorem order (i : Index) (k : Option Index) (h : Incoming i k) :
    (A.plan.block (some i)).b < (A.plan.block k).a := by
  cases k with
  | none => exact A.plan.initial i
  | some j => exact A.plan.backwards j i h

theorem between (i : Index) (k : Option Index) (h : Incoming i k) :
    ∃ p, Gap p ∧ Within p J ∧
      (∀ x ∈ positions (A.support (some i)), p x) ∧
      (∀ b, p (A.plan.ref b)) ∧ Earlier (A.plan.block k) p ∧ ForcesCut M p (A.bands k) := by
  obtain ⟨p,g,l,r⟩ := gap ⟨_,_,A.order i k h⟩
  have before : Earlier (A.plan.block k) p := fun x m => le_of_lt (r x m)
  have left := A.plan.reserved (some i)
  have right := A.plan.reserved k
  refine ⟨p,g,⟨?_,?_⟩,?_,?_,before,(A.copy k).forces _ before⟩
  · exact fun x m => l x (le_trans m (le_of_lt (Lean.Grind.Preorder.lt_trans (left.trans A.plan.bIn).1
      (A.plan.block _).lt)))
  · exact fun x m => Lean.Grind.Preorder.lt_trans (r x m) (Lean.Grind.Preorder.lt_trans (A.plan.block k).lt (right.trans A.plan.bIn).2)
  · exact fun x m => l x (le_of_lt (A.here _ x m).2)
  · exact fun b => l _ (le_of_lt (Lean.Grind.Preorder.lt_trans (A.plan.reference b).1.2
      (Lean.Grind.Preorder.lt_trans A.plan.rb (Lean.Grind.Preorder.lt_trans left.1 (A.plan.block _).lt))))

theorem extend {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
    [IsLinearOrder K] [Lean.Grind.OrderedRing K] (iv : P.IVT K) (f : Map M.F K) :
    ∃ bs : Option Index → List (Band K), ∀ k,
      Represents M.vs.length A.formula (f.env (ctx M.r (A.support k))) (bs k) ∧
      Inside (bs k) (M.vs.map f.map) ∧
      ∀ i, Incoming i k → ∃ p, Gap p ∧ Within p J ∧
        (∀ x ∈ positions (A.support (some i)), p x) ∧
        (∀ b, p (A.plan.ref b)) ∧
        Forces (Fiber.language (fun _ => over f (cutField M.r p))) 0 (M.vs.map f.map) (bs k) := by
  obtain ⟨bs,b⟩ := Classical.axiomOfChoice (fun k => (A.copy k).extend M iv f)
  refine ⟨bs,fun k => ⟨(b k).1,(b k).2.1,fun i h => ?_⟩⟩
  obtain ⟨p,g,w,s,r,e,_⟩ := A.between i k h
  exact ⟨p,g,w,s,r,(b k).2.2 _ e⟩

end Arrangement

end EH26.Frame.Place49
