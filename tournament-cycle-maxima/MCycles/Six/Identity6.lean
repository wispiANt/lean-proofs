module

public import MCycles.Six.Walks6
public import MCycles.Six.Sgn

@[expose] public section

/-!
# The number of 6-cycles of an arbitrary tournament

With `A` the sign matrix, `s = A 1`, `t = A s`, `M = A Aᵀ`, `σ = ∑ s i ^ 2`, `τ = ∑ t i ^ 2`:

`384 c₆ = n⁶ - 9 n⁵ + 21 n⁴ - 22 n³ + 9 n - (6 n³ - 48 n² + 84 n - 66) σ + 21 tr M² - 3 ∑ s⁴
  + 12 ∑ s² t + (6 n - 42) τ + 3 σ² - tr M³`.
-/

namespace SixGap
open Finset Matrix

section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

namespace IsSkew
variable {A : Matrix V V ℚ} (h : IsSkew A)
include h

theorem isAdj : IsAdj (bOf A) := by
  refine ⟨fun i j => ?_, fun i => ?_, fun i j => ?_⟩
  · simp only [bOf]
    by_cases e : i = j
    · subst e; left; simp [h.diag]
    · rcases mul_self_eq_one_iff.mp (h.sq i j e) with e1 | e1
      · right; rw [ite_eq_right e, e1]; norm_num
      · left; rw [ite_eq_right e, e1]; norm_num
  · simp [bOf, h.diag]
  · simp only [bOf]; rw [h.skew i j]
    by_cases e : i = j
    · subst e; simp [h.diag]
    · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]; linear_combination (-1 / 4) * h.sq i j e

/-- Entries of `B²`. -/
theorem P_entry (a b : V) : 4 * (bOf A * bOf A) a b =
    ord V - 2 + (if a = b then 1 else 0) + rs A a - rs A b - 2 * A a b - mM A a b := by
  have e : ∀ c, 4 * (bOf A a c * bOf A c b) = 1 - (if a = c then 1 else 0) - (if c = b then 1 else 0)
      + (if a = c then (if c = b then 1 else 0) else 0) + A a c + A c b
      - (if a = c then A c b else 0) - (if c = b then A a c else 0) + A a c * A c b := by
    intro c; simp only [bOf]; split_ifs <;> ring
  rw [Matrix.mul_apply, mul_sum]
  simp only [e, sum_add_distrib, sum_sub_distrib, sum_ite_eq, sum_ite_eq', mem_univ, ite_true,
    sum_one, h.col]
  rw [show ∑ i, A a i * A i b = -mM A a b by simp [mM, Matrix.mul_apply]]
  simp only [rs]; ring

/-- Entries of `B³`. -/
theorem Q_entry (a b : V) : 8 * (bOf A * bOf A * bOf A) a b =
    (3 * mM A a b - (if a = b then 1 else 0) + (rt A a + rt A b) - rs A a * rs A b
      + (ord V ^ 2 - 3 * ord V + 3))
    + (-mN A a b + 3 * A a b + (ord V - 3) * (rs A a - rs A b)) := by
  have e : ∀ c, 8 * ((bOf A * bOf A) a c * bOf A c b) =
      (ord V - 2 + rs A a) * 1 + (if a = c then 1 else 0) - rs A c - 2 * A a c - mM A a c
      - (if c = b then (4 * (bOf A * bOf A) a c) else 0)
      + (ord V - 2 + rs A a) * A c b + (if a = c then A c b else 0)
      + A b c * rs A c - 2 * (A a c * A c b) - mM A a c * A c b := by
    intro c
    have p := h.P_entry a c
    rw [show 8 * ((bOf A * bOf A) a c * bOf A c b) =
      (4 * (bOf A * bOf A) a c) * (2 * bOf A c b) by ring]
    have q : A b c = -A c b := h.skew c b
    rw [p, q]; simp only [bOf]; split_ifs <;> ring
  rw [Matrix.mul_apply, mul_sum]
  simp only [e, sum_add_distrib, sum_sub_distrib, sum_ite_eq, sum_ite_eq', mem_univ, ite_true,
    ← mul_sum, sum_one, h.col, h.sum_s, h.M_row, h.P_entry]
  have m1 : ∑ i, A a i * A i b = -mM A a b := by simp [mM, Matrix.mul_apply]
  have m2 : ∑ i, mM A a i * A i b = mN A a b := by
    rw [← Matrix.mul_apply]; simp [mN, mM, Matrix.mul_assoc]
  rw [m1, m2]
  have r1 : ∑ i, A a i = rs A a := rfl
  have r2 : ∑ i, A b i * rs A i = rt A b := rfl
  rw [r1, r2]; ring

theorem Q_diag (a : V) : 8 * (bOf A * bOf A * bOf A) a a =
    ord V ^ 2 - 1 + 2 * rt A a - rs A a ^ 2 := by
  rw [h.Q_entry, h.M_diag, h.N_diag, h.diag]; simp only [ite_true]; ring

theorem trace3 : 8 * ∑ a, (bOf A * bOf A * bOf A) a a = ord V * (ord V ^ 2 - 1) - 3 * sg A := by
  rw [mul_sum]
  simp only [h.Q_diag, sum_add_distrib, sum_sub_distrib, ← mul_sum, h.sum_t, sum_c]
  simp only [sg]; ring

theorem sum_diag_sq : 64 * ∑ a, (bOf A * bOf A * bOf A) a a ^ 2 =
    ord V * (ord V ^ 2 - 1) ^ 2 - 6 * (ord V ^ 2 - 1) * sg A + 4 * tau A - 4 * mix A + quart A := by
  have e : ∀ a, 64 * (bOf A * bOf A * bOf A) a a ^ 2 = (ord V ^ 2 - 1) ^ 2
      + 4 * (ord V ^ 2 - 1) * rt A a - 2 * (ord V ^ 2 - 1) * rs A a ^ 2 + 4 * rt A a ^ 2
      - 4 * (rs A a ^ 2 * rt A a) + rs A a ^ 4 := by
    intro a
    rw [show 64 * (bOf A * bOf A * bOf A) a a ^ 2 = (8 * (bOf A * bOf A * bOf A) a a) ^ 2 by ring,
      h.Q_diag]; ring
  rw [mul_sum]
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, h.sum_t, sum_c]
  simp only [sg, tau, mix, quart]; ring

theorem trace6 : 64 * ∑ a, ∑ b, (bOf A * bOf A * bOf A) a b * (bOf A * bOf A * bOf A) b a =
    9 * S4 A + (ord V - 6 * ord V * (ord V - 1) - 2 * (ord V ^ 2 - 3 * ord V + 3) * ord V + 6 * sg A)
      + (2 * ord V * tau A + 2 * sg A ^ 2) + sg A ^ 2
      + (ord V ^ 2 - 3 * ord V + 3) ^ 2 * ord V ^ 2 - 12 * tau A - 6 * tau A
      + 6 * (ord V ^ 2 - 3 * ord V + 3) * sg A - 4 * (ord V ^ 2 - 3 * ord V + 3) * ord V * sg A
      - (S6 A + 9 * (ord V * (ord V - 1)) + (ord V - 3) ^ 2 * (2 * ord V * sg A) - 6 * S4 A
        - 4 * (ord V - 3) * tau A + 12 * (ord V - 3) * sg A) := by
  have e : ∀ a b, 64 * ((bOf A * bOf A * bOf A) a b * (bOf A * bOf A * bOf A) b a) =
      9 * mM A a b ^ 2
      + (if a = b then 1 - 6 * (ord V - 1) - 2 * (ord V ^ 2 - 3 * ord V + 3)
          - 4 * rt A a + 2 * rs A a ^ 2 else 0)
      + (rt A a + rt A b) ^ 2 + (rs A a * rs A b) ^ 2 + (ord V ^ 2 - 3 * ord V + 3) ^ 2 * 1
      + 6 * (mM A a b * (rt A a + rt A b)) - 6 * (mM A a b * (rs A a * rs A b))
      + 6 * (ord V ^ 2 - 3 * ord V + 3) * mM A a b
      - 2 * ((rt A a + rt A b) * (rs A a * rs A b))
      + 2 * (ord V ^ 2 - 3 * ord V + 3) * (rt A a + rt A b)
      - 2 * (ord V ^ 2 - 3 * ord V + 3) * (rs A a * rs A b)
      - (mN A a b ^ 2 + 9 * A a b ^ 2 + (ord V - 3) ^ 2 * (rs A a - rs A b) ^ 2
        - 6 * (mN A a b * A a b) - 2 * (ord V - 3) * (mN A a b * (rs A a - rs A b))
        + 6 * (ord V - 3) * (A a b * (rs A a - rs A b))) := by
    intro a b
    rw [show 64 * ((bOf A * bOf A * bOf A) a b * (bOf A * bOf A * bOf A) b a) =
      (8 * (bOf A * bOf A * bOf A) a b) * (8 * (bOf A * bOf A * bOf A) b a) by ring,
      h.Q_entry a b, h.Q_entry b a, h.M_symm a b, h.N_skew a b, h.skew a b]
    by_cases g : a = b
    · subst g; simp only [ite_true, h.M_diag, h.N_diag, h.diag]; ring
    · simp only [ite_eq_right g, ite_eq_right (Ne.symm g)]; ring
  simp only [mul_sum (a := (64 : ℚ)), e]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, h.D_M, h.D_Mt, h.D_Mss, h.D_tt, h.D_ssss,
    h.D_tss, h.D_AA, h.D_dd, h.D_AN, h.D_Nd, h.D_Ad, sum_ite_eq, mem_univ, ite_true,
    h.sum_s, h.sum_t, sum_c, mul_zero, sum_const_zero]
  simp only [S4, S6, sg]; ring

theorem sum_BPP : 32 * ∑ a, ∑ b, bOf A a b * (bOf A * bOf A) b a ^ 2 =
    ord V ^ 2 * (ord V - 2) ^ 2 - 2 * (ord V - 2) * sg A + S4 A + 2 * ord V * sg A - 8 * sg A
      + 4 * (ord V * (ord V - 1)) - 4 * (ord V - 2) * sg A + 4 * (ord V - 2) * (ord V * (ord V - 1))
      - 4 * (sg A - ord V * (ord V - 1)) - ord V := by
  have e : ∀ a b, 32 * (bOf A a b * (bOf A * bOf A) b a ^ 2)
      + 32 * (bOf A b a * (bOf A * bOf A) a b ^ 2) =
      2 * ((ord V - 2) ^ 2 * 1 - 2 * (ord V - 2) * mM A a b + mM A a b ^ 2
        + (rs A a - rs A b) ^ 2 - 4 * (A a b * (rs A a - rs A b)) + 4 * A a b ^ 2
        - 2 * (ord V - 2) * (A a b * (rs A a - rs A b)) + 4 * (ord V - 2) * A a b ^ 2
        + 2 * (A a b * mM A a b * (rs A a - rs A b)) - 4 * (A a b ^ 2 * mM A a b)
        - if a = b then 1 else 0) := by
    intro a b
    rw [show 32 * (bOf A a b * (bOf A * bOf A) b a ^ 2)
      + 32 * (bOf A b a * (bOf A * bOf A) a b ^ 2) =
      2 * bOf A a b * (4 * (bOf A * bOf A) b a) ^ 2 + 2 * bOf A b a * (4 * (bOf A * bOf A) a b) ^ 2
      by ring, h.P_entry a b, h.P_entry b a, h.M_symm a b]
    simp only [bOf]; rw [h.skew a b]
    by_cases g : a = b
    · subst g; simp only [ite_true, h.M_diag, h.diag]; ring
    · simp only [ite_eq_right g, ite_eq_right (Ne.symm g)]; ring
  have e2 : 2 * (32 * ∑ a, ∑ b, bOf A a b * (bOf A * bOf A) b a ^ 2) =
      ∑ a, ∑ b, (32 * (bOf A a b * (bOf A * bOf A) b a ^ 2)
      + 32 * (bOf A b a * (bOf A * bOf A) a b ^ 2)) := by
    simp only [sum_add_distrib, ← mul_sum]
    rw [sum_comm (f := fun a b => bOf A b a * (bOf A * bOf A) a b ^ 2)]; ring
  simp only [e, ← mul_sum (a := (2 : ℚ)), mul_right_inj' (two_ne_zero' ℚ)] at e2
  rw [e2]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, h.D_M, h.D_AA, h.D_dd, h.D_Ad, h.D_AMd,
    h.D_AAM, sum_ite_eq, mem_univ, ite_true, sum_c]
  simp only [S4]; ring

open scoped Classical in
theorem injective_walks6 :
    64 * ∑ x : Fin 6 → V, (if Function.Injective x then walk6 (bOf A) x else 0) =
    ord V ^ 6 - 9 * ord V ^ 5 + 21 * ord V ^ 4 - 22 * ord V ^ 3 + 9 * ord V
      - (6 * ord V ^ 3 - 48 * ord V ^ 2 + 84 * ord V - 66) * sg A + 21 * S4 A - 3 * quart A
      + 12 * mix A + (6 * ord V - 42) * tau A + 3 * sg A ^ 2 - S6 A := by
  rw [sum_injective6 h.isAdj]
  linear_combination h.trace6 - 3 * h.sum_diag_sq + 6 * h.sum_BPP - 8 * h.trace3

end IsSkew
end

open scoped Classical
variable {V : Type*} [Fintype V]

theorem count_walks6 (T : Tournament V) : 6 * (T.cycleCount 6 : ℚ) =
    ∑ x : Fin 6 → V, if Function.Injective x then walk6 (bOf (sgn T)) x else 0 := by
  have h := cycleCount_mul T 5 (by norm_num)
  have h' : ((6 * T.cycleCount 6 : ℕ) : ℚ) = Nat.card (ClosedSeq T 5) := by exact_mod_cast h
  push_cast at h'
  rw [h', ClosedSeq, Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole]
  refine sum_congr rfl fun x _ => ?_
  simp only [walk6, arc_ind, Finset.prod_ite_zero, Finset.prod_const_one, mem_univ, true_implies]
  by_cases h1 : Function.Injective x <;> simp [h1]

/-- **The number of 6-cycles of any tournament**, in terms of its sign matrix. -/
theorem six_cycles (T : Tournament V) : 384 * (T.cycleCount 6 : ℚ) =
    ord V ^ 6 - 9 * ord V ^ 5 + 21 * ord V ^ 4 - 22 * ord V ^ 3 + 9 * ord V
      - (6 * ord V ^ 3 - 48 * ord V ^ 2 + 84 * ord V - 66) * sg (sgn T) + 21 * S4 (sgn T)
      - 3 * quart (sgn T) + 12 * mix (sgn T) + (6 * ord V - 42) * tau (sgn T) + 3 * sg (sgn T) ^ 2
      - S6 (sgn T) := by
  rw [← (sgn_isSkew T).injective_walks6, ← count_walks6]; ring

end SixGap
