module

public import EH26.SlackTransfer

/-! The original mesh schedule supplies room for one omission.
The extra fee is bounded uniformly in the number of labels. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open scoped Classical

variable {k d t i : Nat} {F : Frame k d} {P Q : Posterior F}


open Cells.Grid (loglog logL largest)
open EH25.Opt (cap)

theorem fine (B d j : Nat) : 32 ≤ (Param.mesh B d j:Rat)*Param.density d := by
  have a := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (Param.u_bound d) 4)
  rw [← Nat.pow_mul,show (32:Nat) = 2^5 by decide,← Nat.pow_add] at a
  have b : 32 * logL d ^ 4 ≤ Param.mesh B d j :=
    Nat.le_trans a (Nat.pow_le_pow_right (by decide) (by
      have : 2 ≤ loglog d := by unfold loglog; omega
      omega))
  have e := Rat.natCast_le_natCast.mpr b
  rw [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat] at e
  apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (n:=4) (Param.lpos d))
  rw [Rat.mul_assoc _ (Param.density d),Param.density_pay,Rat.mul_one]
  exact e

theorem small_limit (k d : Nat) : 16*limit k d ≤ Param.density d ∧ 8*limit k d ≤ 1 := by
  have a := fine (cap k) d (Param.steps d)
  rw [Param.finest] at a
  have h := (Param.heavy_bounds (cap k) d).2.2
  have p : 0 < (largest (cap k) d:Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
  have q : 4 ≤ (largest (cap k) d:Rat) := by
    have b : 4 ≤ largest (cap k) d :=
      Nat.pow_le_pow_right (n:=2) (by decide) (show 2 ≤ Cells.Grid.gridBits (cap k) d by
        unfold Cells.Grid.gridBits loglog; omega)
    simpa using Rat.natCast_le_natCast.mpr b
  have := Rat.mul_le_mul_of_nonneg_right q (Rat.le_of_lt (Param.heavy_bounds (cap k) d).1)
  unfold limit
  constructor
  · apply Rat.le_of_mul_le_mul_left _ p; grind
  grind

theorem negligible (k d : Nat) :
    (((8*loglog d:Nat):Rat)+5)*limit k d ≤ (1/2:Rat)^(8*loglog d) := by
  let n := 8*loglog d
  have ln : 4 ≤ n := by unfold n loglog; omega
  have u : n+5 ≤ 2^n := by
    suffices ∀ m, 4 ≤ m → m+5 ≤ 2^m from this n ln
    intro m h
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases g : 4 ≤ m
      · have := ih g; rw [Nat.pow_succ]; omega
      rw [show m=3 by omega]; decide
  have e := Rat.natCast_le_natCast.mpr u
  rw [Rat.natCast_add,Rat.natCast_ofNat,Rat.natCast_pow,Rat.natCast_ofNat] at e
  have g : 2^n ≤ largest (cap k) d := Nat.pow_le_pow_right (by decide)
    (by unfold n Cells.Grid.gridBits; omega)
  have f := Rat.natCast_le_natCast.mpr g
  rw [Rat.natCast_pow,Rat.natCast_ofNat] at f
  have p : 0 < (largest (cap k) d:Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
  have h : limit k d*(largest (cap k) d:Rat)^2 = 1 :=
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos p))
  have a := Rat.mul_le_mul_of_nonneg_right
    (pow_mono (Rat.pow_nonneg (show (0:Rat) ≤ 2 by decide)) f 2)
    (Rat.le_of_lt (Param.heavy_bounds (cap k) d).1)
  have b := Rat.mul_le_mul_of_nonneg_right e (Rat.le_of_lt (Param.heavy_bounds (cap k) d).1)
  apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (n:=n) (show (0:Rat) < 2 by decide))
  rw [← pow_mul,show (1/2:Rat)*2=1 by decide +kernel,one_pow]
  have := Rat.mul_le_mul_of_nonneg_right b (Rat.pow_nonneg (n:=n)
    (show (0:Rat) ≤ 2 by decide))
  change ((n:Rat)+5)*limit k d * (2:Rat)^n ≤ 1
  rw [show ∀ x : Rat, x^2=x*x from fun _ => by rw [Rat.pow_succ,Rat.pow_one]] at a h
  unfold limit at *
  grind

private theorem combine {x y z t p : Rat} (u : x+5*p ≤ y) (v : z ≤ p) (w : t ≤ 2*p) :
    2*(x+y+z+2*t) ≤ 4*y := by grind

theorem prep_bound {z : Point} {a b : Rat} (H : Prep P Q z a b)
    (l : 3 ≤ 4*a) (loss : 1-a ≤ 2*P.μ z) (gap : (P.xs.length:Rat)*(b-a) ≤ P.μ z)
    (light : Light P) :
    H.stage.law.mean (fun j => (H.stage.after j).avg (fun x => Potential.value (H.toll j x))) ≤
      Param.density d / (loglog d:Rat)^2 := by
  have t := H.charge (by grind) (8*loglog d)
  have u := Rat.mul_le_mul_of_nonneg_left (light z H.member)
    (Rat.add_nonneg (Rat.natCast_nonneg (a:=8*loglog d)) (by decide : (0:Rat) ≤ 5))
  have v := negligible k d
  have p := Rat.pow_pos (n:=2) (Param.vpos d)
  apply Rat.le_trans t
  have w := Rat.le_trans u v
  rw [Rat.add_mul] at w
  apply Rat.le_trans (combine w gap loss)
  apply Rat.le_of_mul_le_mul_right _ p
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p)]
  have := Param.mesh_tail d
  have := Rat.div_mul_cancel (a:=Param.density d) (show (4:Rat) ≠ 0 by decide)
  grind

end EH26.Slack
