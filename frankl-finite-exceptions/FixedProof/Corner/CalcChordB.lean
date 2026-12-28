module

public import FixedProof.Corner.CalcChord

@[expose] public section

/-! Lemma 10 (c): `chord`. -/
open Finset
namespace Corner
variable {r : ℕ}

/-- the second derivative of `G` (pointwise algebra) -/
theorem chord_dd {M K E CW h et lm q v b A A' a F2' F1' F2 : ℝ} (hv : lm * v = 2 * h) (ev : v = q * (1 - q))
    (h0 : 0 < h) (he : h ≤ et) (A0 : 0 < A) (M0 : 0 ≤ M) (K0 : 0 ≤ K)
    (lm0 : 0 < lm) (lmK : lm ≤ K * h) (q0 : 0 ≤ q) (q1 : q ≤ 1) (b1 : |b| ≤ 1) (bq : |q - b| ≤ 2 * h)
    (AA : |A' - A| ≤ CW * et * A) (A2 : A' ≤ 2 * A) (A'0 : 0 ≤ A')
    (aq : |a - q| ≤ (E + 5) * h) (a1 : |a| ≤ 1)
    (e1 : |F2' - lm * A'| ≤ M * (et * h) * A') (e2 : |F1' - A'| ≤ M * h * A') (e3 : |F2 - lm * A| ≤ M * (et * h) * A) :
    |F2' * a ^ 2 + F1' * (2 * h) - b * F2| ≤ (K * (4 * E + 22 + CW) + 7 * M) * et * h * A := by
  have id : F2' * a ^ 2 + F1' * (2 * h) - b * F2 = (F2' - lm * A') * a ^ 2 + (F1' - A') * (2 * h) - b * (F2 - lm * A)
      + lm * (A' * ((a - q) * (a + q)) + q * (A' - A) + (q - b) * A) := by
    rw [ev] at hv; linear_combination (-A') * hv
  rw [id]
  have et0 : 0 < et := h0.trans_le he
  have sq : a ^ 2 ≤ 1 := by
    have := abs_le.1 a1; nlinarith
  have t1 : |(F2' - lm * A') * a ^ 2| ≤ 2 * M * et * h * A := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
    calc |F2' - lm * A'| * a ^ 2 ≤ M * (et * h) * A' * 1 := mul_le_mul e1 sq (sq_nonneg a) (by positivity)
      _ ≤ M * (et * h) * (2 * A) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left A2 (by positivity)
      _ = _ := by ring
  have t2 : |(F1' - A') * (2 * h)| ≤ 4 * M * et * h * A := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * h)]
    calc |F1' - A'| * (2 * h) ≤ M * h * A' * (2 * h) := mul_le_mul_of_nonneg_right e2 (by positivity)
      _ ≤ M * h * (2 * A) * (2 * et) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left A2 (by positivity)) (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  have t3 : |b * (F2 - lm * A)| ≤ M * et * h * A := by
    rw [abs_mul]
    calc |b| * |F2 - lm * A| ≤ 1 * (M * (et * h) * A) := mul_le_mul b1 e3 (abs_nonneg _) zero_le_one
      _ = _ := by ring
  have aq2 : |a + q| ≤ 2 := by
    calc |a + q| ≤ |a| + |q| := abs_add_le _ _
      _ ≤ 1 + 1 := add_le_add a1 (by rw [abs_of_nonneg q0]; exact q1)
      _ = 2 := by norm_num
  have p1 : |A' * ((a - q) * (a + q))| ≤ 2 * A * ((E + 5) * h * 2) := by
    rw [abs_mul, abs_of_nonneg A'0, abs_mul]
    exact mul_le_mul A2 (mul_le_mul aq aq2 (abs_nonneg _) (by have := abs_nonneg (a - q); linarith)) (by positivity) (by positivity)
  have p2 : |q * (A' - A)| ≤ CW * et * A := by
    rw [abs_mul, abs_of_nonneg q0]
    calc q * |A' - A| ≤ 1 * |A' - A| := mul_le_mul_of_nonneg_right q1 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact AA
  have p3 : |(q - b) * A| ≤ 2 * h * A := by
    rw [abs_mul, abs_of_pos A0]; exact mul_le_mul_of_nonneg_right bq A0.le
  have inner : |A' * ((a - q) * (a + q)) + q * (A' - A) + (q - b) * A| ≤ (4 * E + 22 + CW) * et * A := by
    have hA : h * A ≤ et * A := mul_le_mul_of_nonneg_right he A0.le
    have := abs_add_le (A' * ((a - q) * (a + q)) + q * (A' - A)) ((q - b) * A)
    have := abs_add_le (A' * ((a - q) * (a + q))) (q * (A' - A))
    have E0 : 0 ≤ E + 5 := by
      have := abs_nonneg (a - q); have := (abs_nonneg _).trans aq
      by_contra hh; push_neg at hh; nlinarith
    have : 2 * A * ((E + 5) * h * 2) ≤ (4 * E + 20) * (et * A) := by
      have : 2 * A * ((E + 5) * h * 2) = (4 * E + 20) * (h * A) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hA (by linarith)
    have e5 : (4 * E + 22 + CW) * et * A = (4 * E + 20) * (et * A) + CW * et * A + 2 * (et * A) := by ring
    linarith
  have t4 : |lm * (A' * ((a - q) * (a + q)) + q * (A' - A) + (q - b) * A)| ≤ K * (4 * E + 22 + CW) * et * h * A := by
    rw [abs_mul, abs_of_pos lm0]
    have I0 : 0 ≤ (4 * E + 22 + CW) * et * A := (abs_nonneg _).trans inner
    calc lm * |_| ≤ K * h * ((4 * E + 22 + CW) * et * A) := mul_le_mul lmK inner (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have := abs_add_le ((F2' - lm * A') * a ^ 2 + (F1' - A') * (2 * h) - b * (F2 - lm * A))
    (lm * (A' * ((a - q) * (a + q)) + q * (A' - A) + (q - b) * A))
  have := abs_sub ((F2' - lm * A') * a ^ 2 + (F1' - A') * (2 * h)) (b * (F2 - lm * A))
  have := abs_add_le ((F2' - lm * A') * a ^ 2) ((F1' - A') * (2 * h))
  have e6 : (K * (4 * E + 22 + CW) + 7 * M) * et * h * A
      = 2 * M * et * h * A + 4 * M * et * h * A + M * et * h * A + K * (4 * E + 22 + CW) * et * h * A := by ring
  linarith

end Corner
