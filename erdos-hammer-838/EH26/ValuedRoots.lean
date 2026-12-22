module

public import EH26.ValuedVariation

/-! Uniform variation by synthetic division. A linear factor adds
at most two changes. A root-free polynomial has constant sign. -/

@[expose] public section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

namespace Variation
open Trajectory

theorem linear (a : F) : Limited 2 (fun x => sign (x-a)) := by
  intro xs
  refine ⟨fun x => if x < a then 0 else if x = a then 1 else 2,?_,?_,?_⟩
  · intro x y h; grind
  · intro x; grind
  intro x _ y _ h
  unfold sign
  grind

theorem polynomial (iv : P.IVT F) (l : List F) :
    Limited (2*l.length) (fun x => sign (ev l x)) := by
  induction l using WellFounded.induction (measure (fun l : List F => l.length)).wf with
  | h l ih =>
    by_cases n : l = []
    · subst l
      simp only [ev_nil,List.length_nil,Nat.mul_zero]
      exact Limited.const _
    by_cases z : ∃ a, ev l a = 0
    · obtain ⟨a,ha⟩ := z
      have len : (P.sec a l).length + 1 = l.length := by
        cases l with
        | nil => contradiction
        | cons => rw [P.sec_len,List.length_cons]
      have u := ih (P.sec a l) (show (P.sec a l).length < l.length by omega)
      rw [show 2*l.length = 2 + 2*(P.sec a l).length by omega]
      apply (linear a).combine u
      intro x y hx hy
      apply P.sign_eq
      rw [P.factor l x a,P.factor l y a,ha,AddCommMonoid.zero_add,AddCommMonoid.zero_add,
        sg_mul,sg_mul]
      simp only [sg,hx,hy]
    have no (x : F) : P.H l x ≠ 0 := fun k => z ⟨x,k⟩
    apply ((Limited.const (X:=F) ()).weaken (Nat.zero_le (2*l.length))).map
    intro x y _
    rcases LinearOrder.trichotomy x y with lt|eq|gt
    · exact P.sign_eq (P.const_sign iv (b:=false) lt (no x) (no y) fun t _ _ => no t)
    · rw [eq]
    exact P.sign_eq (P.const_sign iv (b:=false) gt (no y) (no x) fun t _ _ => no t).symm

def weight (a : Term) := 2*(Poly.collect (0,0) a).length

theorem term (iv : P.IVT F) (e : Env F) (a : Term) :
    Limited (weight a) (fun x => sign (a.eval (ops F) (adj e x))) := by
  let p := Poly.spec (ops F) (Tree.pad (ops F) e) (Poly.collect (0,0) a)
  have eq (x : F) : ev p x = a.eval (ops F) (adj e x) := by
    unfold p ev
    rw [Poly.collect_eval _ (ringOps F)]
    congr 1
    funext i j k
    cases i with
    | zero => cases j <;> cases k <;> simp [Field.put,adj,extend,Tree.pad]
    | succ i => rfl
  have h := polynomial iv p
  simp only [eq] at h
  exact (h.weaken (by simp [p,weight]))

variable {A : Type}

def treeWeight : Tree A → Nat
  | .leaf _ => 0
  | .ask t f => weight t + treeWeight (f .neg) + treeWeight (f .zero) + treeWeight (f .pos)

theorem tree (iv : P.IVT F) (e : Env F) (a : Tree A) :
    Limited (treeWeight a) (fun x => Tree.run (ringOps F).toGround (adj e x) a) := by
  induction a with
  | leaf a => exact Limited.const a
  | ask t f ih =>
    apply ((((term iv e t).pair (ih .neg)).pair (ih .zero)).pair (ih .pos)).map
    intro x y k
    simp only [Prod.mk.injEq] at k
    rw [Tree.run_ask,Tree.run_ask]
    change Tree.run _ _ (f (sign _)) = Tree.run _ _ (f (sign _))
    rw [k.1.1.1]
    cases sign (t.eval (ops F) (adj e y)) <;> first | exact k.1.1.2 | exact k.1.2 | exact k.2

end Variation
end EH26.Valued
