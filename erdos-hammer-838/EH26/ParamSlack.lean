module

public import EH26.ParamGain
public import EH26.ParamSample

/-! The two independent tolerances in the slot sum. The first uses
only the exponent. The second uses only the evaluator precision. -/

@[expose] public section
namespace EH26.Param
open Cells.Grid EH25.Opt EH25.Geo Erdos838.Core Registers
open Extract (Register)

def peak (B d : Nat) := logL d + B

theorem peak_bound (B : Nat) {d q : Nat} (h : q ≤ d) :
    (q:Rat)*B ≤ (2:Rat)^(peak B d) := by
  rw [← Rat.natCast_ofNat (a:=2),← Rat.natCast_pow,← Rat.natCast_mul,
    Rat.natCast_le_natCast,peak,Nat.pow_add]
  have u := Nat.lt_log2_self (n:=d)
  have v := Nat.pow_le_pow_right (show 0 < 2 by decide)
    (show d.log2+1 ≤ logL d by unfold logL; omega)
  exact Nat.mul_le_mul (Nat.le_trans h (Nat.le_trans (Nat.le_of_lt u) v)) (Nat.le_of_lt (Geo.power_growth B))

def pathCost (B S C d : Nat) :=
  (S:Rat)*(4*(peak B d:Rat)+42 + 3*allowance B C d)

def exposure (B S C d : Nat) :=
  2*((d:Rat)/logL d + 3*pathCost B S C d)

theorem exposure_small (B S C : Nat) : Sublinear (exposure B S C) := by
  have h := ((((Sublinear.logarithm.add (Sublinear.constant B)).scale 4).add
    (Sublinear.constant 42)).add ((allowance_small B C).scale 3)).scale S
  have e := (Sublinear.overLog.add (h.scale 3)).scale 2
  change Sublinear fun d => exposure B S C d
  simpa only [exposure,pathCost,peak,Rat.natCast_add,Rat.natCast_ofNat] using e

def Accurate (S A m : Nat) (ε : Rat) := 6*(S:Rat)*A*radius m ≤ ε/2

theorem accuracy (S A M : Nat) {ε : Rat} (pe : 0 < ε) :
    ∃ N ≥ M, ∀ m ≥ N, 0 < m ∧ Accurate S A m ε := by
  have p := quotient_pos pe (by decide : (0:Rat) < 2)
  obtain ⟨N,hm,pn,u⟩ := Log.huge (ε/2) (6*(S:Rat)*A*10) p M
  refine ⟨N,hm,fun m t => ⟨by omega,?_⟩⟩
  have v := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (show N ≤ m+1 by omega)) (Rat.le_of_lt p)
  have c := Rat.natCast_pos.mpr (Nat.succ_pos m)
  unfold Accurate radius
  apply Rat.le_of_mul_le_mul_right _ c
  rw [Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt c),Rat.mul_comm (ε/2)]
  exact Rat.le_trans (Rat.le_of_lt u) v

theorem rounding {A S d m q : Nat} {ε : Rat} (N : Nat) (h : q ≤ d)
    (p : Accurate S A m ε) :
    6*Rows.roundoff N S q A m ≤ (N:Rat)*d*(ε/2) := by
  have a := Rat.mul_le_mul_of_nonneg_left p
    (Rat.mul_nonneg (Rat.natCast_nonneg (a:=N)) (Rat.natCast_nonneg (a:=d)))
  apply Rat.le_trans _ a
  have u := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h)
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a:=N))
      (Rat.natCast_nonneg (a:=S))) (Rat.mul_nonneg (Rat.natCast_nonneg (a:=A))
      (Rat.le_of_lt (radius_pos m))))
  unfold Rows.roundoff
  grind

variable {X I : Type} [DecidableEq I] {a : Account X I}
  {q B d S C r : Nat} {length : I → Nat → Rat} (z : Exits a q B d length)

theorem path_bound (clock : a.slots.length = S) (hd : 0 < d) (h : q ≤ d)
    (g : (largest B d:Rat)^2 ≤ d)
    (cost : total a.xs (fun x => (z.g x:Rat)) ≤ (a.xs.length:Rat)*gain B C q d) :
    z.budget (peak B d) ≤ (a.xs.length:Rat)*pathCost B S C d := by
  have u := Rat.le_trans cost (Rat.mul_le_mul_of_nonneg_left (gain_bound B C hd h g)
    Rat.natCast_nonneg)
  have v := Rat.mul_le_mul_of_nonneg_left u (Rat.natCast_nonneg (a:=S))
  rw [Exits.budget,clock,pathCost]
  grind

theorem slack {A m : Nat} {ε : Rat} (f : Sampling a r q d)
    (clock : a.slots.length = S) (hd : 0 < d) (h : q ≤ d)
    (g : (largest B d:Rat)^2 ≤ d)
    (cost : total a.xs (fun x => (z.g x:Rat)) ≤ (a.xs.length:Rat)*gain B C q d)
    (enough : exposure B S C d ≤ d*(ε/2)) (p : Accurate S A m ε) :
    2*((f.bits:Rat)+3*r*(z.budget (peak B d)+Rows.roundoff a.xs.length a.slots.length q A m)) ≤
      (r:Rat)*d*a.xs.length*ε := by
  rw [clock]
  have u := Rat.mul_le_mul_of_nonneg_left (path_bound z clock hd h g cost)
    (Rat.natCast_nonneg (a:=r))
  have v := Rat.mul_le_mul_of_nonneg_left (rounding a.xs.length h p)
    (Rat.natCast_nonneg (a:=r))
  have w := Rat.mul_le_mul_of_nonneg_left enough
    (Rat.mul_nonneg (Rat.natCast_nonneg (a:=r)) (Rat.natCast_nonneg (a:=a.xs.length)))
  have t := f.rate h
  have e := congrArg (fun x : Rat => (r:Rat)*d*a.xs.length*x)
    (show ε/2*2 = ε from Rat.div_mul_cancel (by decide))
  unfold exposure at w
  grind

end EH26.Param
