module

public import EH26.RegisterEndpoint
public import EH26.RegisterPrecision

/-! Sufficient boundary using only the peak-charge, non-dense gain,
transcript and finite alphabet budgets. -/

@[expose] public section
namespace EH26.Registers
open Erdos838.Core EH25.Geo
open Extract (Register tol penalty)
variable {X I : Type} [DecidableEq I] {k n m d b : Nat} {ε : Rat}

structure Ready (k n m d b : Nat) (ε : Rat) where
  X : Type
  I : Type
  eq : DecidableEq I
  a : @Account X I eq
  p : Pruning (X × Nat)
  q : Nat
  R : I → Register k n m d ε
  data : @Plan X I eq k n m d ε a p q R
  r : Nat
  bits : Nat
  large : 0 < d
  precision : 0 < m
  used : 0 < r
  selected : @Account.Selection X I eq a r bits
  B : Nat
  A : Nat
  peak : Nat
  size : (q:Rat)*B ≤ (2:Rat)^peak
  exits : @Exits X I eq a q B d (fun i => (R i).length)
  few : ∀ i ∈ a.ids, ∀ s ∈ a.slots,
    (data.slot i s).as.length + (data.slot i s).bs.length ≤ A
  slack : letI := eq
    2*((bits:Rat)+3*r*(exits.budget peak+Rows.roundoff a.xs.length a.slots.length q A m)) ≤
      (r:Rat)*d*a.xs.length*ε
  small : 2*penalty b*((p.B:Rat)*p.ρ+p.extra) ≤ tol k

def Ready.input (w : Ready k n m d b ε) : Input k n m d b ε := by
  letI := w.eq
  refine ⟨w.X,w.I,w.eq,w.a,w.p,w.q,w.R,w.data,w.r,w.bits,w.large,w.precision,w.used,
    w.selected,w.exits.error,w.exits.path,?_,w.small⟩
  have u := w.exits.bound w.size
  have v := w.data.rows.precision_bound (B:=w.A) w.few
  have t := Rat.mul_le_mul_of_nonneg_left (show
      Rows.pathBudget (a:=w.a) w.exits.error + w.a.sum w.data.rows.precision ≤
      w.exits.budget w.peak + Rows.roundoff w.a.xs.length w.a.slots.length w.q w.A m by grind)
    (Rat.mul_nonneg (show (0:Rat) ≤ 3 by decide) (Rat.natCast_nonneg (a:=w.r)))
  have s := w.slack
  grind

end EH26.Registers
