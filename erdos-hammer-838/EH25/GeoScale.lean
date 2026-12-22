module

public import EH25.GeoTriangle

/-! Integer scales for the two exponential estimates in the cutting. -/

@[expose] public section
namespace EH25.Geo.Cutting

theorem complement_power (a : Rat) (n : Nat) (ha : 0 ≤ a) (small : a ≤ 1) :
    (1-a)^n * (1+a)^n ≤ 1 := by
  rw [← pow_mul]
  have p := Rat.mul_nonneg (show 0 ≤ 1-a by grind) (show 0 ≤ 1+a by grind)
  have u := sq_nn a
  have v := pow_mono p (show (1-a)*(1+a) ≤ 1 by grind) n
  rwa [one_pow] at v

theorem growth (a : Rat) (b : Nat) (ha : 0 ≤ a) (small : a ≤ 1)
    (batch : 2*(b:Rat)*a ≤ 1) : (1+a)^b ≤ 2 := by
  have low := bernoulli b a (by grind)
  have nn := Rat.pow_nonneg (n:=b) (show 0 ≤ 1+a by grind)
  have g := Rat.mul_le_mul_of_nonneg_left low (show (0:Rat) ≤ 2 by decide)
  rw [show 2*(1-(b:Rat)*a) = 2-2*b*a by grind] at g
  have t := Rat.mul_le_mul_of_nonneg_right (show 1 ≤ 2*(1-a)^b by grind) nn
  have q := complement_power a b ha small
  rw [Rat.one_mul,Rat.mul_assoc] at t
  exact Rat.le_trans t (by simpa using Rat.mul_le_mul_of_nonneg_left q (show (0:Rat) ≤ 2 by decide))

theorem decay (a : Rat) (t : Nat) (ha : 0 ≤ a) (small : a ≤ 1)
    (batch : 1 ≤ (t:Rat)*a) : (1-a)^t * 2 ≤ 1 := by
  have e := bernoulli t (-a) (by grind)
  rw [show 1 - -a = 1+a by grind] at e
  rw [show 1-(t:Rat)* -a = 1+t*a by grind] at e
  have aux (x : Rat) (h : 1 ≤ x) : 2 ≤ 1+x := by grind
  have l : 2 ≤ (1+a)^t := Rat.le_trans (aux _ batch) e
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left l (Rat.pow_nonneg (by grind)))
    (complement_power a t ha small)

theorem decreasing (a : Rat) (p : 0 ≤ a) (small : a ≤ 1) {m n : Nat} (le : m ≤ n) :
    a^n ≤ a^m := by
  induction le with
  | refl => exact Rat.le_refl
  | @step k _ ih =>
    have e := Rat.mul_le_mul_of_nonneg_left small (Rat.pow_nonneg (n:=k) p)
    rw [Rat.mul_one] at e
    rw [Rat.pow_succ]
    exact Rat.le_trans e ih

theorem sample_room (n L t s : Nat) (a : Rat) (ha : 0 ≤ a) (small : a ≤ 1)
    (batch : 1 ≤ (t:Rat)*a) (length : t*(L+L+1) ≤ s)
    (labels : n+1 ≤ 2^L) : (1-a)^s*(n*n:Nat) < 1 := by
  have e := decay a t ha small batch
  have p : 0 ≤ 1-a := by grind
  have u := pow_mono (Rat.mul_nonneg (Rat.pow_nonneg p) (show (0:Rat) ≤ 2 by decide))
    e (L+L+1)
  rw [pow_mul,one_pow,← pow_exp] at u
  have v := decreasing (1-a) p (by grind) length
  have y := Rat.mul_le_mul_of_nonneg_right v
    (Rat.pow_nonneg (n:=L+L+1) (show (0:Rat) ≤ 2 by decide))
  have z := Rat.le_trans y u
  rw [pow_add 2 (L+L),pow_add 2 L,Rat.pow_one] at z
  have le := Rat.natCast_le_natCast.mpr (Nat.mul_le_mul
    (show n ≤ 2^L by omega) (show n ≤ 2^L by omega))
  rw [Rat.natCast_mul (2^L),Rat.natCast_pow,Rat.natCast_ofNat] at le
  have j := Rat.mul_le_mul_of_nonneg_left le (Rat.pow_nonneg (n:=s) p)
  rw [← Rat.mul_assoc] at z
  grind

theorem count_limit (n L k m b r : Nat) (a : Rat) (ha : 0 ≤ a) (small : a ≤ 1)
    (batch : 2*(b:Rat)*a ≤ 1) (count : m ≤ b*r) (labels : n+1 ≤ 2^L)
    (exp : (2:Rat)^k ≤ (1+a)^m * ((2*((n+1)*(n+1)):Nat):Rat)) :
    k ≤ r+(L+L+1) := by
  have u := pow_inc (a:=1+a) (by grind) count
  rw [pow_exp] at u
  have v := pow_mono (Rat.pow_nonneg (show 0 ≤ 1+a by grind))
    (growth a b ha small batch) r
  have le := Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_left 2 (Nat.mul_le_mul labels labels))
  have z : ((2*((n+1)*(n+1)):Nat):Rat) ≤ (2:Rat)^(L+L+1) := by
    rw [Rat.natCast_mul 2 (2^L*2^L),Rat.natCast_mul (2^L),Rat.natCast_pow,
      Rat.natCast_ofNat] at le
    rw [Rat.pow_succ,pow_add,Rat.mul_comm]
    exact le
  have h := Rat.le_trans exp
    (mul_le (Rat.le_trans u v) z Rat.natCast_nonneg (Rat.pow_nonneg (by decide)))
  rw [← pow_add] at h
  apply Classical.byContradiction
  intro no
  have e := pow_inc (a:=2) (by decide) (show r+(L+L+1)+1 ≤ k by omega)
  rw [Rat.pow_succ _ (r+(L+L+1))] at e
  have p := Rat.pow_pos (n:=r+(L+L+1)) (show (0:Rat) < 2 by decide)
  have z := Rat.le_trans e h
  have aux (x : Rat) (u : 0 < x) (v : x*2 ≤ x) : False := by grind
  exact aux _ p z

end EH25.Geo.Cutting
