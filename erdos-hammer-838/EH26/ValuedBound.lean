module

public import EH26.ValuedSample

/-! Computable variation bounds in either sort, independent of all
parameters including free group entries. -/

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
variable {A : Type}

def fieldBound : Test A → Nat
  | .leaf _ => 0
  | .ask t f => weight t + fieldBound (f .neg) + fieldBound (f .zero) + fieldBound (f .pos)
  | .lt l y n => treeWeight (attach (ratio l)) + fieldBound y + fieldBound n

def groupBound : Test A → Nat
  | .leaf _ => 0
  | .ask _ f => groupBound (f .neg) + groupBound (f .zero) + groupBound (f .pos)
  | .lt _ y n => 1 + groupBound y + groupBound n

theorem mixedField (h : Laws v) (e : Env F) (u : Nat → G) (p : Test A) :
    Limited (fieldBound p) (fun x => Test.run v (adj e x) u p) := by
  induction p with
  | leaf a => exact Limited.const a
  | ask t f ih =>
    apply ((((term h.ivt e t).pair (ih .neg)).pair (ih .zero)).pair (ih .pos)).map
    intro x y k
    simp only [Prod.mk.injEq] at k
    rw [Test.run,Test.run,k.1.1.1]
    cases sign (t.eval (ops F) (adj e y)) <;> first | exact k.1.1.2 | exact k.1.2 | exact k.2
  | lt l a b ha hb =>
    apply (((inequality h e u l).pair ha).pair hb).map
    intro x y k
    simp only [Prod.mk.injEq] at k
    rw [Test.run,Test.run,k.1.2,k.2]
    split <;> split <;> grind

theorem threshold (a : G) : Limited 1 (fun x => x < a) ∧ Limited 1 (fun x => a < x) := by
  constructor
  · intro xs
    exact ⟨fun x => if x < a then 0 else 1,fun _ _ _ => by grind,fun _ => by grind,
      fun x _ y _ h => propext (by grind)⟩
  · intro xs
    exact ⟨fun x => if a < x then 1 else 0,fun _ _ _ => by grind,fun _ => by grind,
      fun x _ y _ h => propext (by grind)⟩

theorem affine (d : Divisible G) (v : Valuation F G) (e : Env F) (u : Nat → G) (l : Lin) :
    Limited 1 (fun x => l.eval v e (cons x u) < 0) := by
  simp only [split_eq v e u _ l]
  cases splitLin l with | mk i y =>
  cases i with
  | ofNat n =>
    cases n with
    | zero =>
      change Limited 1 (fun x : G => (0:Int) • x + y.eval v e u < 0)
      simp only [IntModule.zero_zsmul,AddCommMonoid.zero_add]
      exact (Limited.const _).weaken (by decide)
    | succ n =>
      apply (threshold (Bound.atPoint d v e u ⟨n,.scale (-1) y,true⟩)).1.map
      intro x z k
      exact (propext (positive_iff v e u d n y true x)).trans
        (k.trans (propext (positive_iff v e u d n y true z).symm))
  | negSucc n =>
    apply (threshold (Bound.atPoint d v e u ⟨n,y,true⟩)).2.map
    intro x z k
    exact (propext (negative_iff v e u d n y true x)).trans
      (k.trans (propext (negative_iff v e u d n y true z).symm))

theorem mixedGroup (d : Divisible G) (v : Valuation F G) (e : Env F) (u : Nat → G) (p : Test A) :
    Limited (groupBound p) (fun x => Test.run v e (cons x u) p) := by
  induction p with
  | leaf a => exact Limited.const a
  | ask t f ih =>
    apply (((ih .neg).pair (ih .zero)).pair (ih .pos)).map
    intro x y k
    simp only [Prod.mk.injEq] at k
    rw [Test.run,Test.run]
    cases sign (t.eval (ops F) e) <;> first | exact k.1.1 | exact k.1.2 | exact k.2
  | lt l a b ha hb =>
    apply (((affine d v e u l).pair ha).pair hb).map
    intro x y k
    simp only [Prod.mk.injEq] at k
    rw [Test.run,Test.run,k.1.2,k.2]
    split <;> split <;> grind

theorem field (h : Laws v) (e : Env F) (u : Nat → G) (p : Formula) :
    Limited (fieldBound p.reduce) (fun x => p.holds v (adj e x) u) := by
  apply (mixedField h e u p.reduce).map
  intro x y k
  exact propext ((p.reduce_iff h _ _).symm.trans ((Iff.of_eq (congrArg (· = true) k)).trans
    (p.reduce_iff h _ _)))

theorem group (h : Laws v) (e : Env F) (u : Nat → G) (p : Formula) :
    Limited (groupBound p.reduce) (fun x => p.holds v e (cons x u)) := by
  apply (mixedGroup h.div v e u p.reduce).map
  intro x y k
  exact propext ((p.reduce_iff h _ _).symm.trans ((Iff.of_eq (congrArg (· = true) k)).trans
    (p.reduce_iff h _ _)))

end Variation
end EH26.Valued
