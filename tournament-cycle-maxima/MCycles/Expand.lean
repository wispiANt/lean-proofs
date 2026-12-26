module

public import MCycles.Spec

@[expose] public section

/-!
# Traces of the powers of `P`

`tr P ^ j` is expanded at the eigenvalue `t = 1 / n` of doubly regular tournaments. The first-order
term is `O(X)` and the second-order term has a sign.
-/

namespace SavchenkoEight
open Finset Matrix

set_option linter.unusedSectionVars false

theorem rem_bounds (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t z : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ z → z ≤ 1 →
    (z - t) ^ 2 * z ^ j ≤ z ^ (j + 2) - t ^ (j + 2) - (j + 2) * t ^ (j + 1) * (z - t) ∧
    z ^ (j + 2) - t ^ (j + 2) - (j + 2) * t ^ (j + 1) * (z - t) ≤ (z - t) ^ 2 * (z ^ j + C * t) := by
  induction j with
  | zero =>
    refine ⟨0, le_rfl, fun t z _ _ _ _ => ⟨le_of_eq ?_, le_of_eq ?_⟩⟩ <;> push_cast <;> ring
  | succ j ih =>
    obtain ⟨C, C0, hC⟩ := ih
    refine ⟨C + (j + 2), by positivity, fun t z t0 t1 z0 z1 => ?_⟩
    obtain ⟨a, b⟩ := hC t z t0 t1 z0 z1
    have e : z ^ (j + 1 + 2) - t ^ (j + 1 + 2) - ((j + 1 : ℕ) + 2) * t ^ (j + 1 + 1) * (z - t) =
        z * (z ^ (j + 2) - t ^ (j + 2) - (j + 2) * t ^ (j + 1) * (z - t)) +
        (j + 2) * t ^ (j + 1) * (z - t) ^ 2 := by push_cast; ring
    rw [e]
    have sq := sq_nonneg (z - t)
    have tj : t ^ (j + 1) ≤ t := by
      calc t ^ (j + 1) ≤ t ^ 1 := pow_le_pow_of_le_one t0 t1 (by omega)
        _ = t := pow_one t
    constructor
    · have h1 := mul_le_mul_of_nonneg_left a z0
      have h2 : 0 ≤ ((j : ℝ) + 2) * t ^ (j + 1) * (z - t) ^ 2 := by positivity
      calc _ = z * ((z - t) ^ 2 * z ^ j) := by ring
        _ ≤ _ := by linarith
    · have h1 := mul_le_mul_of_nonneg_left b z0
      have h2 : ((j : ℝ) + 2) * t ^ (j + 1) * (z - t) ^ 2 ≤ (j + 2) * t * (z - t) ^ 2 := by gcongr
      have h3 : z * ((z - t) ^ 2 * (C * t)) ≤ 1 * ((z - t) ^ 2 * (C * t)) :=
        mul_le_mul_of_nonneg_right z1 (by positivity)
      calc _ ≤ z * ((z - t) ^ 2 * (z ^ j + C * t)) + (j + 2) * t * (z - t) ^ 2 := by linarith
        _ = (z - t) ^ 2 * z ^ (j + 1) + z * ((z - t) ^ 2 * (C * t)) + (j + 2) * t * (z - t) ^ 2 := by
            ring
        _ ≤ _ := by linarith

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSgn A) (hn : 1 ≤ n)
include hA hn

theorem tpos : (0 : ℝ) < 1 / n := by have := npos hA hn; positivity
theorem tle : (1 : ℝ) / n ≤ 1 := by
  rw [div_le_one (npos hA hn)]; exact_mod_cast hn

theorem xX_le : xX A ≤ 1 / 2 := by
  have n0 := npos hA hn
  have a := ns_bB hA hn 1
  have e : bv A 1 = bB A *ᵥ 1 := by rw [bv_succ, bv_zero]
  rw [← e, ns_one hA hn] at a
  have : ns (1 : Fin n → ℝ) = n := by simp [ns]
  rw [this] at a
  have : (n : ℝ) * (2 * xX A) ≤ n * 1 := by linarith
  linarith [le_of_mul_le_mul_left this n0]

theorem yY_le : yY A ≤ 1 := by
  have n0 := npos hA hn
  have := hA.ee_le
  rw [oo_fin] at this
  rw [yY, div_le_one (by positivity)]; exact this

/-- Eigenvalues of `P` with one of them, at most `X`, set apart. -/
theorem spec' : ∃ (z : Fin n → ℝ) (o : Fin n), (∀ i, 0 ≤ z i ∧ z i ≤ 1 / 2) ∧ z o ≤ xX A ∧
    ∑ i ∈ univ.erase o, (z i - 1 / n) ^ 2 =
      yY A - 2 * (1 / n) * xX A - z o ^ 2 + 2 * (1 / n) * z o ∧
    ∀ j : ℕ, (pP A ^ (j + 2)).trace = (n - 1) * (1 / (n : ℝ)) ^ (j + 2) + z o ^ (j + 2) -
      (j + 2) * (1 / (n : ℝ)) ^ (j + 1) * z o + ∑ i ∈ univ.erase o, (z i ^ (j + 2) -
        (1 / (n : ℝ)) ^ (j + 2) - (j + 2) * (1 / (n : ℝ)) ^ (j + 1) * (z i - 1 / n)) := by
  have n0 := npos hA hn
  obtain ⟨z, u, o, hz, -, -, u1, hd, zo⟩ := spec hA hn
  have tr : ∀ j, (pP A ^ j).trace = ∑ i, z i ^ j := by
    intro j
    simp only [Matrix.trace, Matrix.diag, hd]
    rw [sum_comm]
    simp only [← mul_sum, u1, mul_one]
  have spl : ∀ f : Fin n → ℝ, ∑ i, f i = f o + ∑ i ∈ univ.erase o, f i := fun f =>
    (add_sum_erase _ f (mem_univ o)).symm
  have card : ((univ.erase o).card : ℝ) = n - 1 := by
    rw [card_erase_of_mem (mem_univ o), card_univ, Fintype.card_fin, Nat.cast_sub hn]; simp
  have s1 : ∑ i ∈ univ.erase o, z i = 1 - 1 / n - z o := by
    have a := tr 1
    simp only [pow_one] at a
    rw [tr_P hA hn, spl] at a
    linarith
  have s2 : ∑ i ∈ univ.erase o, z i ^ 2 =
      1 / n - (1 / n) ^ 2 + yY A - 2 * (1 / n) * xX A - z o ^ 2 := by
    have a := tr 2
    rw [tr_P2 hA hn, spl] at a
    linarith
  have nt : (n : ℝ) * (1 / n) = 1 := by field_simp
  refine ⟨z, o, hz, zo, ?_, fun j => ?_⟩
  · have : ∀ i, (z i - 1 / n) ^ 2 = z i ^ 2 - 2 * (1 / n) * z i + (1 / (n : ℝ)) ^ 2 := fun i => by
      ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, s1, s2, sum_const, nsmul_eq_mul,
      card]
    linear_combination (1 / (n : ℝ)) * nt
  · rw [tr, spl]
    simp only [sum_sub_distrib, ← mul_sum, s1, sum_const, nsmul_eq_mul, card]
    linear_combination -((j : ℝ) + 2) * (1 / (n : ℝ)) ^ (j + 1) * nt

/-- For regular tournaments the traces are at least those of doubly regular ones. -/
theorem trace_ge (h0 : xX A = 0) (j : ℕ) :
    (n - 1) * (1 / (n : ℝ)) ^ (j + 2) ≤ (pP A ^ (j + 2)).trace := by
  obtain ⟨z, o, hz, zo, -, h⟩ := spec' hA hn
  have t0 := tpos hA hn
  have t1 := tle hA hn
  have : z o = 0 := le_antisymm (by rw [← h0]; exact zo) (hz o).1
  rw [h, this]
  obtain ⟨C, -, hC⟩ := rem_bounds j
  have : 0 ≤ ∑ i ∈ univ.erase o, (z i ^ (j + 2) -
        (1 / (n : ℝ)) ^ (j + 2) - (j + 2) * (1 / (n : ℝ)) ^ (j + 1) * (z i - 1 / n)) :=
    sum_nonneg fun i _ => le_trans (mul_nonneg (sq_nonneg _) (pow_nonneg (hz i).1 _))
      (hC _ _ t0.le t1 (hz i).1 (by linarith [(hz i).2])).1
  simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, sub_zero, add_zero]
  linarith

/-- The third power. -/
theorem trace_three : (n - 1) * (1 / (n : ℝ)) ^ 3 + 2 * (1 / n) * yY A - 9 * (1 / n) * xX A ≤
    (pP A ^ 3).trace := by
  obtain ⟨z, o, hz, zo, s2, h⟩ := spec' hA hn
  have t0 := tpos hA hn
  have t1 := tle hA hn
  have x0 := xX_nonneg hA hn
  have x1 := xX_le hA hn
  have h1 := h 1
  have : 2 * (1 / (n : ℝ)) * ∑ i ∈ univ.erase o, (z i - 1 / (n : ℝ)) ^ 2 ≤ ∑ i ∈ univ.erase o, (z i ^ (1 + 2) -
        (1 / (n : ℝ)) ^ (1 + 2) - (((1 : ℕ) : ℝ) + 2) * (1 / (n : ℝ)) ^ (1 + 1) * (z i - 1 / n)) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have : 0 ≤ z i * (z i - 1 / n) ^ 2 := mul_nonneg (hz i).1 (sq_nonneg _)
    push_cast
    nlinarith
  rw [s2] at this
  have e3 : pP A ^ 3 = pP A ^ (1 + 2) := rfl
  rw [e3, h1]
  set R := ∑ i ∈ univ.erase o, (z i ^ (1 + 2) -
        (1 / (n : ℝ)) ^ (1 + 2) - (((1 : ℕ) : ℝ) + 2) * (1 / (n : ℝ)) ^ (1 + 1) * (z i - 1 / n))
  set t := 1 / (n : ℝ)
  push_cast
  have z0 := (hz o).1
  have zz : z o ^ 2 ≤ xX A := by nlinarith
  have tt : t ^ 2 * z o ≤ t * xX A := by
    calc t ^ 2 * z o = t * (t * z o) := by ring
      _ ≤ t * (1 * xX A) := by gcongr
      _ = _ := by ring
  have z3 : 0 ≤ z o ^ 3 := by positivity
  have p1 : t * z o ^ 2 ≤ t * xX A := by gcongr
  have p2 : 0 ≤ t * t * z o := by positivity
  have p3 : t * (t * xX A) ≤ t * (1 * xX A) := by gcongr
  nlinarith

omit hA hn in
/-- **Expansion with coefficients.** -/
theorem trace_comb (α : ℕ → ℝ) (J : ℕ) (κ : ℝ) (k0 : 0 ≤ κ)
    (hκ : ∀ z : ℝ, 0 ≤ z → z ≤ 1 / 2 → κ ≤ ∑ j ∈ range J, α j * z ^ j) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsSgn A → 1 ≤ n →
      κ * yY A - C * (1 / n * yY A + xX A) ≤
        ∑ j ∈ range J, α j * ((pP A ^ (j + 2)).trace - (n - 1) * (1 / (n : ℝ)) ^ (j + 2)) := by
  choose D D0 hD using rem_bounds
  set E := ∑ j ∈ range J, |α j| * D j with hE
  set F := ∑ j ∈ range J, |α j| * (j + 3) with hF
  have E0 : 0 ≤ E := sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (D0 j)
  have F0 : 0 ≤ F := sum_nonneg fun j _ => by positivity
  refine ⟨3 * E + F + 3 * κ, by positivity, fun n A hA hn => ?_⟩
  obtain ⟨z, o, hz, zo, s2, h⟩ := spec' hA hn
  have t0 := tpos hA hn
  have t1 := tle hA hn
  have x0 := xX_nonneg hA hn
  have y0 := yY_nonneg hA hn
  have x1 := xX_le hA hn
  have z0 := (hz o).1
  set t := 1 / (n : ℝ) with ht
  set S := ∑ i ∈ univ.erase o, (z i - t) ^ 2 with hS
  have S1 : S ≤ yY A + 2 * xX A := by rw [s2]; nlinarith [mul_nonneg t0.le x0, sq_nonneg (z o)]
  have S2 : yY A - 3 * xX A ≤ S := by
    rw [s2]
    have : t * xX A ≤ 1 * xX A := by gcongr
    have : z o ^ 2 ≤ xX A := by nlinarith
    nlinarith [mul_nonneg t0.le z0]
  have low : ∀ i, (z i - t) ^ 2 * (∑ j ∈ range J, α j * z i ^ j) - E * t * (z i - t) ^ 2 ≤
      ∑ j ∈ range J, α j * (z i ^ (j + 2) - t ^ (j + 2) - (j + 2) * t ^ (j + 1) * (z i - t)) := by
    intro i
    rw [mul_sum, hE, sum_mul, sum_mul, ← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    obtain ⟨a, b⟩ := hD j t (z i) t0.le t1 (hz i).1 (by linarith [(hz i).2])
    set r := z i ^ (j + 2) - t ^ (j + 2) - (j + 2) * t ^ (j + 1) * (z i - t)
    have c : |r - (z i - t) ^ 2 * z i ^ j| ≤ (z i - t) ^ 2 * (D j * t) := by
      rw [abs_le]; constructor
      · have := mul_nonneg (sq_nonneg (z i - t)) (mul_nonneg (D0 j) t0.le); linarith
      · linarith
    have d := neg_abs_le (α j * (r - (z i - t) ^ 2 * z i ^ j))
    rw [abs_mul] at d
    have e := mul_le_mul_of_nonneg_left c (abs_nonneg (α j))
    nlinarith
  have first : ∀ j : ℕ, |z o ^ (j + 2) - (j + 2) * t ^ (j + 1) * z o| ≤ (j + 3) * xX A := by
    intro j
    have a : z o ^ (j + 2) ≤ xX A := by
      calc z o ^ (j + 2) ≤ z o ^ 1 := pow_le_pow_of_le_one z0 (by linarith) (by omega)
        _ ≤ _ := by rw [pow_one]; exact zo
    have b : t ^ (j + 1) ≤ 1 := pow_le_one₀ t0.le t1
    have c : ((j : ℝ) + 2) * t ^ (j + 1) * z o ≤ (j + 2) * 1 * xX A := by gcongr
    have d : 0 ≤ z o ^ (j + 2) := by positivity
    have e : 0 ≤ ((j : ℝ) + 2) * t ^ (j + 1) * z o := by positivity
    rw [abs_le]; constructor <;> nlinarith
  have total : ∑ j ∈ range J, α j * ((pP A ^ (j + 2)).trace - (n - 1) * t ^ (j + 2)) =
      ∑ j ∈ range J, α j * (z o ^ (j + 2) - (j + 2) * t ^ (j + 1) * z o) +
      ∑ i ∈ univ.erase o, ∑ j ∈ range J,
        α j * (z i ^ (j + 2) - t ^ (j + 2) - (j + 2) * t ^ (j + 1) * (z i - t)) := by
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [h, ← mul_sum]; ring
  rw [total]
  have p1 : -(F * xX A) ≤
      ∑ j ∈ range J, α j * (z o ^ (j + 2) - (j + 2) * t ^ (j + 1) * z o) := by
    rw [hF, sum_mul, ← sum_neg_distrib]
    refine sum_le_sum fun j _ => ?_
    have d := neg_abs_le (α j * (z o ^ (j + 2) - (j + 2) * t ^ (j + 1) * z o))
    rw [abs_mul] at d
    have e := mul_le_mul_of_nonneg_left (first j) (abs_nonneg (α j))
    nlinarith
  have p2 : κ * S - E * t * S ≤ ∑ i ∈ univ.erase o, ∑ j ∈ range J,
        α j * (z i ^ (j + 2) - t ^ (j + 2) - (j + 2) * t ^ (j + 1) * (z i - t)) := by
    rw [hS, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => le_trans ?_ (low i)
    have := mul_le_mul_of_nonneg_left (hκ (z i) (hz i).1 (hz i).2) (sq_nonneg (z i - t))
    linarith
  have q1 := mul_le_mul_of_nonneg_left S2 k0
  have q2 : E * t * S ≤ E * t * (yY A + 2 * xX A) := by gcongr
  have q3 : E * t * xX A ≤ E * 1 * xX A := by gcongr
  have q4 : 0 ≤ E * (t * yY A) := by positivity
  have q5 : 0 ≤ F * (t * yY A) := by positivity
  have q6 : 0 ≤ κ * (t * yY A) := by positivity
  have q7 : 0 ≤ E * xX A := by positivity
  nlinarith

end SavchenkoEight
