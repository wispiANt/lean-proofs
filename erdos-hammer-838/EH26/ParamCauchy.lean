module

public import EH26.ParamSmall

/-! Numerical part. Work directly with the squared
Cauchy–Schwarz bound to avoid any square roots or real exponents. -/

@[expose] public section
namespace EH26.Param
open Cells.Grid

def cost (B C d : Nat) := C * sampleSize d^4 * largest B d^2 * cutoff d^3

private theorem algebra (u t D C d : Nat) :
    (40*u)^2 * (C*(u^2)^4*t^2*(d*u^7)^3) * D^4 =
      (1600*C*D^4*u^31*t^2)*d^3 := by
  rw [Nat.mul_pow (40:Nat),← Nat.pow_mul, Nat.mul_pow d,← Nat.pow_mul]
  rw [show u^31 = u^2*u^(2*4)*u^(7*3) by rw [← Nat.pow_add,← Nat.pow_add]]
  grind

theorem cost_bound (k B C : Nat) : Eventually fun d => ∀ S : Band.Source k d,
    (40*logL d)^2 * cost B C d ≤ S.F.q^4 := by
  let D := inverseScale k
  apply (subpower B (1600*C*D^4) 31 2).map
  intro d h S
  have p : 0 < EH25.Opt.mBase k := by unfold EH25.Opt.mBase; omega
  have u : 0 < D := Nat.mul_pos (Nat.mul_pos (by decide) p) p
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=4) u)
  rw [cost,sampleSize,cutoff,algebra,← Nat.mul_pow]
  have v := Nat.mul_le_mul_right (d^3) h
  rw [Nat.mul_comm d (d^3),← Nat.pow_succ] at v
  exact Nat.le_trans v (Nat.pow_le_pow_left (source_bounds S).1 _)

theorem cauchy {v w : Rat} {d q B C : Nat}
    (p : 0 < q) (nn : 0 ≤ w) (ready : (40*logL d)^2 * cost B C d ≤ q^4)
    (square : v^2*(q:Rat)^4 ≤ w^2*(cost B C d:Rat)) :
    40*(logL d:Rat)*v ≤ w := by
  have a := Rat.natCast_le_natCast.mpr ready
  rw [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_mul,Rat.natCast_ofNat,Rat.natCast_pow] at a
  have b := Rat.mul_le_mul_of_nonneg_left a (Rat.pow_nonneg (n:=2) nn)
  have e := Rat.mul_le_mul_of_nonneg_left square
    (Rat.pow_nonneg (n:=2) (Rat.mul_nonneg (show (0:Rat) ≤ 40 by decide)
      (Rat.natCast_nonneg (a:=logL d))))
  have u : (40*(logL d:Rat)*v)^2 ≤ w^2 := by
    apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (n:=4) (Rat.natCast_pos.mpr p))
    rw [EH25.Geo.pow_mul,Rat.mul_assoc]
    apply Rat.le_trans e
    apply Rat.le_trans _ b
    rw [Rat.mul_comm _ (w^2*_)]
    grind
  generalize 40*(logL d:Rat)*v = x at *
  apply Classical.byContradiction
  intro no
  have h := Rat.not_le.mp no
  have t := Rat.mul_lt_mul_of_pos_left h (show 0 < x by grind)
  have j := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt h) nn
  simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at u
  grind

end EH26.Param
