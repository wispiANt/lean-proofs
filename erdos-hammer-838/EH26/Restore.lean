module

public import EH26.GeoDyadic

/-! Restoring discarded points by steep doubling, at integer logarithm precision. -/

@[expose] public section
namespace EH26.Splice
open EH26.Geo

theorem dyadic_step {d i : Nat} (hi : i < d) :
    (g (2^(i+1))).log2 ≤ (g (2^i)).log2 + 7*d := by
  have p : 0 < 2^i := Nat.pow_pos (by decide)
  have a : 2^i + 2 ≤ 2^(i+2) := by rw [Nat.pow_add]; omega
  have w := g_double (2^i)
  rw [Nat.pow_two] at w
  have b := Nat.le_trans w (Nat.mul_le_mul_left _ (Nat.mul_le_mul a a))
  have c := Nat.mul_le_mul_right (2^(i+2)*2^(i+2))
    (Nat.le_of_lt (Nat.lt_log2_self (n:=g (2^i))))
  have u := Nat.le_trans b c
  rw [← Nat.pow_add,← Nat.pow_add] at u
  have v := log_mono u
  rw [Nat.log2_two_pow] at v
  rw [Nat.pow_succ]
  omega

theorem dyadic_iter {i d : Nat} (hi : i ≤ d) (j : Nat) (hj : j ≤ d-i) :
    (g (2^(i+j))).log2 ≤ (g (2^i)).log2 + j*(7*d) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have b := dyadic_step (i:=i+j) (d:=d) (by omega)
    specialize ih (by omega)
    rw [Nat.succ_mul, ← Nat.add_assoc i j 1]
    omega

theorem restore {m n k : Nat} (mn : m ≤ n) (pm : 0 < m) (pn : 2 ≤ n)
    (pk : k ≤ n.log2) (loss : k*(n.log2-m.log2) ≤ n.log2) :
    k*(g n).log2 ≤ k*(g m).log2 + 14*n.log2^2 := by
  have hi := log_mono mn
  have u := dyadic_iter hi (n.log2-m.log2) (Nat.le_refl _)
  rw [Nat.add_sub_of_le hi] at u
  have a := (dyadic_log n pn).2
  have b := log_mono (g_mono (Nat.log2_self_le (n:=m) (by omega)))
  have cmp : (g n).log2 ≤ (g m).log2 + (n.log2-m.log2)*(7*n.log2) + 7*n.log2 := by omega
  have t := Nat.mul_le_mul_left k cmp
  have c := Nat.mul_le_mul_right (7*n.log2) loss
  have e := Nat.mul_le_mul_right (7*n.log2) pk
  grind

end EH26.Splice
