module

public import EH26.SweepCompact
public import EH26.SweepIndependent
public import EH26.SweepPivot
public import EH26.SweepRender

/-! Combining the word, field, independence and unbounded pivot tests.
The remaining positive input is a translation between winning sweeps
and finite descriptions giving these semantic obligations. -/

@[expose] public section
namespace EH26.Sweep
open EH25.SweepCodes EH25.SweepOrder
open Scalar Flags
open scoped Pivot

def finite (n : Nat) : Enum (Fin n) := ⟨List.finRange n,Pivot.fin_mem⟩

structure PivotTask (a k : Nat) where
  dataCount : Nat
  labelCount : Nat
  arityBound : Nat
  table : Pivot.Base a (Fin dataCount) (Fin labelCount) (Fin k)
  available : ∀ d x y ps, Decidable (table.allowed d x y ps)
  order : Pivot.OrderTable (Fin labelCount)

namespace PivotTask
variable {a k : Nat} (q : PivotTask a k) (d : Directions (Fin k))

def catalog : Pivot.Catalog q.table :=
  ⟨finite _,finite _,q.available⟩

def passes := Pivot.test q.table q.catalog d q.order q.arityBound

def Valid : Prop :=
  Erdos838.Group.OrderChecks (Pivot.reader d q.order) 3 ∧
    ∀ w, ¬ Erdos838.Group.Fails (Pivot.weighted q.table) (Pivot.reader d q.order) q.arityBound w

theorem passes_iff : q.passes d = true ↔ q.Valid d := Pivot.test_iff _ _ _ _ _

end PivotTask

end EH26.Sweep
