module

public import EH26.ParamSchedule

/-! Padded ordinary test counts and sparse alphabet costs. -/

@[expose] public section
namespace EH26.Param
open EH25.Geo Cells.Grid

theorem letter_bound {q d : Nat} (h : q ≤ d) : letter q ≤ 16*logL d := by
  have p := Nat.lt_log2_self (n:=d)
  have t := Nat.mul_le_mul (show q+1 ≤ 2^(d.log2+1) by omega)
    (Nat.mul_le_mul_left 16 (show q+1 ≤ 2^(d.log2+1) by omega))
  have b : 2^(d.log2+1)*(16*2^(d.log2+1)) = 2^(4+(d.log2+1+(d.log2+1))) := by
    rw [Nat.pow_add (m:=4),Nat.pow_add (n:=d.log2+1) (m:=d.log2+1)]
    grind
  rw [b] at t
  have z : (q+1)*(16*(q+1))+1 ≤ 2^(4+(d.log2+1+(d.log2+1))+1) := by
    rw [Nat.pow_succ]
    have := Nat.pow_pos (n:=4+(d.log2+1+(d.log2+1))) (show 0 < 2 by decide)
    omega
  have g := Geo.log_mono z
  rw [Nat.log2_two_pow] at g
  unfold letter logL
  omega

theorem sparse_nn (B q d : Nat) : 0 ≤ sparse B q d :=
  Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt (slope_pos d)))
    (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)

theorem sparse_pay (B q d : Nat) :
    sparse B q d * (logL d:Rat)^2 = 16*(q:Rat)*B := by
  have h := slope_pay d
  unfold sparse
  have := congrArg (fun x : Rat => 4*x*((q:Rat)*B)) h
  grind

theorem sparse_count (B : Nat) {q d : Nat} (h : q ≤ d) :
    sparse B q d ≤ 16*(d:Rat)*B := by
  have v : 1 ≤ (logL d:Rat)^2 := by
    rw [← Rat.natCast_pow]
    exact Rat.natCast_le_natCast.mpr (Nat.pow_pos (by unfold logL; omega))
  have u := Rat.mul_le_mul_of_nonneg_left v (sparse_nn B q d)
  rw [Rat.mul_one,sparse_pay] at u
  have t := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h)
    (Rat.natCast_nonneg (a:=B))
  grind

theorem sparse_gain (B : Nat) {q d : Nat} (h : q ≤ d) :
    sparse B q d * letter q ≤ ((256*B:Nat):Rat)*((d:Rat)/logL d) := by
  have e := Rat.natCast_le_natCast.mpr (letter_bound h)
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at e
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left e (sparse_nn B q d))
  apply Rat.le_of_mul_le_mul_right _ (lpos d)
  rw [Rat.mul_assoc ((256*B:Nat):Rat),Rat.div_mul_cancel (Rat.ne_of_gt (lpos d)),
    Rat.natCast_mul,Rat.natCast_ofNat]
  have a := sparse_pay B q d
  rw [Rat.pow_succ,Rat.pow_one] at a
  have t := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h)
    (Rat.natCast_nonneg (a:=B))
  grind

def multiplier (B : Nat) := 5+16*B

theorem rounds_bound (B : Nat) {d q : Nat} (h : q ≤ d) (g : (largest B d:Rat)^2 ≤ d) :
    rounds B q d ≤ (multiplier B:Rat)*d*(logL d:Rat)^4 := by
  have v : 1 ≤ (logL d:Rat)^4 := by
    rw [← Rat.natCast_pow]
    exact Rat.natCast_le_natCast.mpr (Nat.pow_pos (by unfold logL; omega))
  have a := Rat.mul_le_mul_of_nonneg_left v (Rat.natCast_nonneg (a:=d))
  have b := Rat.mul_le_mul_of_nonneg_right a (Rat.natCast_nonneg (a:=B))
  rw [rounds,heavy_count,dense_count,multiplier,Rat.natCast_add,Rat.natCast_mul,
    Rat.natCast_ofNat,Rat.natCast_ofNat]
  have := sparse_count B h
  grind

theorem trunc_bound (B : Nat) {q d : Nat} (p : 0 < d) (h : q ≤ d)
    (g : (largest B d:Rat)^2 ≤ d) : trunc B q d ≤ (multiplier B:Rat)/logL d := by
  have c := Rat.natCast_pos.mpr (cutoff_pos p)
  apply Rat.le_of_mul_le_mul_right _ (lpos d)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (lpos d)),Rat.mul_comm]
  apply Rat.le_of_mul_le_mul_right _ c
  rw [Rat.mul_assoc,trunc,Rat.div_mul_cancel (Rat.ne_of_gt c),cutoff,Rat.natCast_mul,
    Rat.natCast_pow]
  have e := Rat.mul_le_mul_of_nonneg_left (rounds_bound B h g) (Rat.le_of_lt (lpos d))
  have a : (logL d:Rat)^5 ≤ (logL d:Rat)^7 := by
    rw [← Rat.natCast_pow,← Rat.natCast_pow,Rat.natCast_le_natCast]
    exact Nat.pow_le_pow_right (by unfold logL; omega) (by decide)
  have b := Rat.mul_le_mul_of_nonneg_left a
    (Rat.mul_nonneg (Rat.natCast_nonneg (a:=multiplier B)) (Rat.natCast_nonneg (a:=d)))
  rw [Rat.pow_succ _ 4] at b
  grind

end EH26.Param
