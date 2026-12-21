module

public import BM.Statement
public import EH26.ValuedField
public import EH26.FrameRoots
public import EH26.FrameModel

@[expose] public section

/-! Effective elimination for the two-sorted local language. -/
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

open Trajectory Test

structure Laws (v : Valuation F G) : Prop where
  onto : Onto v
  ivt : P.IVT F
  div : Divisible G
  nz : Nonzero G

theorem natural (iv : P.IVT F) (nz : Nonzero (Natural.Group F)) :
    Laws (Natural.value F) :=
  ⟨Natural.onto,iv,Natural.divisible iv,nz⟩

theorem first {I : Type} (U : Ultra I) {cap : I → Nat} (h : Tall U cap) :
    Laws (Natural.value (U.Power R)) :=
  natural (U.ivt R.ivt) (unlimited U h)

namespace Formula

def holds (v : Valuation F G) (e : Env F) (u : Nat → G) : Formula → Prop
  | .pure p => p.holds (ops F) e
  | .cmp a b => a.eval v e u < b.eval v e u
  | .neg p => ¬ p.holds v e u
  | .both p q => p.holds v e u ∧ q.holds v e u
  | .exF p => ∃ x, p.holds v (adj e x) u
  | .exG p => ∃ x, p.holds v e (cons x u)

theorem reduce_iff (h : Laws v) (e : Env F) (u : Nat → G) (p : Formula) :
    run v e u p.reduce = true ↔ p.holds v e u := by
  induction p generalizing e u with
  | pure p => exact pure_iff v h.ivt e u p
  | cmp a b => simp [reduce,holds,less_eq,run]
  | neg p ih => exact (flip_iff _ _ _ _).trans (not_congr (ih e u))
  | both p q ih jh => exact (both_iff _ _ _ _ _).trans (and_congr (ih e u) (jh e u))
  | exF p ih =>
    exact (field_iff _ _ _ h.onto h.ivt h.div h.nz _).trans (exists_congr fun x => ih _ _)
  | exG p ih => exact (group_iff _ _ _ h.div h.nz _).trans (exists_congr fun x => ih _ _)

end Formula
end EH26.Valued
