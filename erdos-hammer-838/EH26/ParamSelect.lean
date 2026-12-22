module

public import EH26.ParamGrid

/-! The finite parameter choice. The growth
argument tolerates the weaker lower bound τ/4. -/

@[expose] public section
namespace EH26.Param
open Cells.Grid EH25.Geo

def block (d : Nat) := 2*(loglog d)^6
def repeats (d : Nat) := 6*loglog d
def lowerDiv (d : Nat) := 4*(logL d)^4
def mismatch (C d : Nat) := ((C*loglog d:Nat):Rat)/ratio d

theorem block_pos (d : Nat) : 0 < block d :=
  Nat.mul_pos (by decide) (Nat.pow_pos (by unfold loglog; omega))

theorem block_fit {d : Nat} (h : 12 ≤ loglog d) : block d * repeats d ≤ steps d := by
  let v := loglog d
  have t : 12 ≤ v^2 := Nat.le_trans h (by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by unfold v; omega))
  have u := Nat.mul_le_mul_left (v^7) t
  rw [← Nat.pow_add] at u
  change 2*v^6*(6*v) ≤ v^9
  apply Nat.le_trans _ u
  rw [Nat.pow_succ v 6]
  grind

theorem escape_nat {B d : Nat} (h : B ≤ loglog d) : B*lowerDiv d < 2^repeats d := by
  have v : 2 ≤ loglog d := by unfold loglog; omega
  have l := Nat.lt_of_le_of_lt h (Geo.power_growth (loglog d))
  have p : 0 < lowerDiv d := Nat.mul_pos (by decide) (Nat.pow_pos (by unfold logL; omega))
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right l p)
  have a := Nat.mul_le_mul_left (2^loglog d) (Nat.mul_le_mul_left (2^2)
    (Nat.pow_le_pow_left (u_bound d) 4))
  rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add] at a
  exact Nat.le_trans a (Nat.pow_le_pow_right (by decide) (by unfold repeats; omega))

theorem fit_nat {C d : Nat} (h : C ≤ loglog d) :
    block d * (C*loglog d) * lowerDiv d ≤ ratio d := by
  let v := loglog d
  have a : v ≤ 2^v := Nat.le_of_lt (Geo.power_growth v)
  have b := Nat.le_trans h a
  have u := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_left (2^1) (Nat.pow_le_pow_left a 6)) (Nat.mul_le_mul b a))
    (Nat.mul_le_mul_left (2^2) (Nat.pow_le_pow_left (u_bound d) 4))
  rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add,
    ← Nat.pow_add] at u
  apply Nat.le_trans u
  apply Nat.pow_le_pow_right (by decide)
  unfold v loglog
  omega

theorem block_eq (d : Nat) : 2/(block d:Rat) = relative d := by
  have p := Rat.natCast_pos.mpr (block_pos d)
  have e : relative d*(loglog d:Rat)^6 = 1 := Rat.div_mul_cancel
    (Rat.ne_of_gt (Rat.pow_pos (vpos d)))
  have r : relative d * (block d:Rat) = 2 := by
    rw [block,Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat]
    grind
  calc
    _ = relative d * block d / (block d:Rat) := by rw [r]
    _ = _ := by rw [Rat.div_def,Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt p),Rat.mul_one]

theorem lower_eq (d : Nat) : density d/4 * lowerDiv d = 1 := by
  have a := density_pay d
  rw [lowerDiv,Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat,← Rat.mul_assoc,
    Rat.div_mul_cancel (by decide)]
  exact a

theorem fits {C d : Nat} (h : C ≤ loglog d) :
    (block d:Rat)*mismatch C d ≤ density d/4 := by
  have p := Rat.natCast_pos.mpr (show 0 < lowerDiv d from
    Nat.mul_pos (by decide) (Nat.pow_pos (by unfold logL; omega)))
  have r := Rat.natCast_pos.mpr (show 0 < ratio d by have := wide d; omega)
  have u := Rat.natCast_le_natCast.mpr (fit_nat h)
  rw [Rat.natCast_mul,Rat.natCast_mul] at u
  apply Rat.le_of_mul_le_mul_right _ p
  rw [lower_eq]
  apply Rat.le_of_mul_le_mul_right _ r
  rw [Rat.one_mul,Rat.mul_assoc,Rat.mul_comm (lowerDiv d:Rat),← Rat.mul_assoc,
    Rat.mul_assoc (block d:Rat),mismatch,Rat.div_mul_cancel (Rat.ne_of_gt r)]
  exact u

theorem dense_scale (B C : Nat) :
    Eventually fun d => ∀ h f : Nat → Rat,
      (∀ i ≤ steps d, density d/4 ≤ h i ∧ h i ≤ B) →
      (∀ i < steps d, f i ≤ h (i+1)+mismatch C d) →
      ∃ i < steps d, f i ≤ (1+relative d)*h i := by
  apply (grows (12+B+C)).map
  intro d a h f lower step
  have u := a.2.2
  have z := (lower 0 (Nat.zero_le _)).1
  have p : 0 < density d/4 := quotient_pos (density_pos d) (by decide)
  have m := Rat.mul_lt_mul_of_pos_right
    (Rat.natCast_lt_natCast.mpr (escape_nat (B:=B) (d:=d) (by omega))) p
  rw [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat,Rat.mul_assoc,
    Rat.mul_comm (lowerDiv d:Rat),lower_eq,Rat.mul_one] at m
  have j := Rat.mul_le_mul_of_nonneg_left z (Rat.pow_nonneg (n:=repeats d)
    (show (0:Rat) ≤ 2 by decide))
  rw [← block_eq]
  exact scale_selection (block_pos d) (block_fit (by omega)) (fun i hi => (lower i hi).2)
    (Rat.le_trans (Rat.le_of_lt p) z) (by grind) (fun i hi =>
      Rat.le_trans (fits (by omega)) (lower i (Nat.le_of_lt hi)).1) step

end EH26.Param
