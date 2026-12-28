module

public import FixedProof.Lemma62Statements
public import FixedProof.TerminalRowTail

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace Last

set_option maxHeartbeats 1000000 in
/-- The terminal-row failure probability at the threshold of Lemma
62(a), for the actual composition cutoff. -/
theorem lemma62_terminal_rows {r n m d K L : ℕ}
    (hm : 0 < m) (hB : ((r - 1) * L : ℕ) ≤ m) (hL : L ≤ m)
    (f : Test n m d K ((r - 1) * L) L) {c : Fin n → ℝ} (hc : Centred m c)
    {C : ℝ} (hC : 0 < C) (norm : √(normSq c) ≤ C * √(m : ℝ)) (q : ℕ) :
    let B := (r - 1) * L
    let X := XT (U := IU n m) (V := OV n m) f.onOrders K ((d : ℤ) - K) B L
    let Y := YT (U := IU n m) (V := OV n m) f.onOrders K ((d : ℤ) - K) B L
    E2 (IU n m) (OV n m) (fun w v => ii (¬ lemma62Good m c (X w v) (Y w v))) ≤
      12 * momC (10 * q + 20 : ℕ) * C ^ (10 * q + 20) / (√(m : ℝ)) ^ q := by
  intro B X Y
  let k : ℕ := 10 * q + 20
  let P := √(m : ℝ)
  let A := (m : ℝ) ^ (11 / 20 : ℝ)
  have k2 : 2 ≤ k := by dsimp [k]; omega
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have P0 : 0 < P := Real.sqrt_pos.mpr m0
  have A0 : 0 < A := Real.rpow_pos_of_pos m0 _
  have normI : √(∑ x ∈ IU n m, c x ^ 2) ≤ C * P :=
    (Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))).trans norm
  have normO : √(∑ x ∈ OV n m, c x ^ 2) ≤ C * P :=
    (Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))).trans norm
  have fit (w : Od (IU n m)) (v : Od (OV n m)) :
      co f.onOrders K ((d : ℤ) - K) (B : ℤ) (L : ℤ) w v ∈ Icc (-(B : ℤ)) (L : ℤ) := by
    unfold co
    exact mem_Icc.mpr ⟨Last.cut_ge _ _ _, Last.cut_le _ (by omega)⟩
  have mass := terminal_side_score_tail hc.1 hc.2 k k2 A0 (mul_nonneg hC.le P0.le) normI normO fit
  have cards : ((Icc (-(B : ℤ)) (L : ℤ)).card : ℝ) ≤ 3 * P ^ 2 := by
    rw [Int.card_Icc, Real.sq_sqrt m0.le]
    have e : ((L : ℤ) + 1 - -(B : ℤ)).toNat ≤ 3 * m := by
      change B ≤ m at hB
      omega
    exact_mod_cast e
  have ratio : (P / A) ^ k = 1 / P ^ (q + 2) := by
    dsimp only [P, A, k]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub m0, ← Real.rpow_mul_natCast m0.le,
      ← Real.rpow_mul_natCast m0.le]
    have e : ((1 / 2 : ℝ) - 11 / 20) * ↑(10 * q + 20) = -((1 / 2 : ℝ) * ↑(q + 2)) := by
      push_cast
      ring
    rw [e, Real.rpow_neg m0.le]; exact (one_div _).symm
  refine mass.trans ?_
  have coeff : 0 ≤ 4 * momC k * (C * P / A) ^ k := by have := momC_pos (k : ℝ); positivity
  refine (mul_le_mul_of_nonneg_right cards coeff).trans_eq ?_
  rw [mul_div_assoc, mul_pow, ratio, pow_add]
  field_simp
  ring

end Last
