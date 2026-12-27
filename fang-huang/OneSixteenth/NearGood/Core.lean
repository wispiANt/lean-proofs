module
public import OneSixteenth.CertNear

@[expose] public section


/-! # The near comparison with abstract kernel values

The kernel values normalized by `λ₂` are
`x, 1, y, z` at levels `1..4`, at most `b` in absolute value at levels `3..n-1`, and at most `1`
at level `n`. The algebra follows `nearCheck_sound` (CertNear.lean). -/
namespace FangHuang
open Finset

theorem near_core (n : ℕ) (hn : 5 ≤ n) (L : ℕ → ℝ) (x y z b : ℝ) (e1 : L 1 = x) (e2 : L 2 = 1)
    (e3 : L 3 = y) (e4 : L 4 = z) (hb : ∀ j, 3 ≤ j → j < n → |L j| ≤ b) (hLn : |L n| ≤ 1)
    (b1 : b ≤ 1) (hxb : 2 ≤ x + b)
    (k1 : 0 ≤ x + 2 + 12*y + 4*z - 19*b) (k2 : 0 ≤ 5*x + 8*y - 10 - 3*b)
    (k3 : 0 ≤ 9*x + 4*y + 4*z - 14 - 3*b) (k4 : 0 ≤ 13*x + 16*y - 26 - 3*b)
    (w : ℕ → ℝ) (hw0 : w 0 = 1) (η1 η2 η3 η4 : ℝ) (V : ℕ → ℝ) (H : Near n w η1 η2 η3 η4 V) :
    ∑ j ∈ range (n+1), L j * w j ≤ L 0 + 4*x + 6 + 4*y + z := by
  obtain ⟨h1, h2, h3, h4, small, pos, v0, total, w1, w2, w3, w4, high, v1, v12, vn, v1n, v2n⟩ := H
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n-5, by omega⟩
  have s3 (g : ℕ → ℝ) : ∑ j ∈ range (k+5+1), g j = g 0 + g 1 + g 2 + ∑ i ∈ range (k+3), g (i+3) := by
    rw [show k+5+1 = k+3+1+1+1 by omega, sum_range_succ', sum_range_succ', sum_range_succ']; ring
  have pt : ∀ i ∈ range (k+3), L (i+3) * w (i+3) ≤ L (i+3) * (w (i+3) - V (i+3)) + b * V (i+3)
      + if i = k+2 then (1-b) * V (k+5) else 0 := by
    intro i hi
    have hi := mem_range.mp hi
    have hV := pos (i+3)
    have e : L (i+3) * w (i+3) = L (i+3) * (w (i+3) - V (i+3)) + L (i+3) * V (i+3) := by ring
    rw [e]
    have a : L (i+3) * V (i+3) ≤ |L (i+3)| * V (i+3) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hV
    split
    · next hh =>
      subst hh
      have : |L (k+2+3)| * V (k+2+3) ≤ 1 * V (k+2+3) := mul_le_mul_of_nonneg_right hLn hV
      rw [show k+2+3 = k+5 by omega] at *
      nlinarith
    · next hh =>
      have : |L (i+3)| * V (i+3) ≤ b * V (i+3) :=
        mul_le_mul_of_nonneg_right (hb (i+3) (by omega) (by omega)) hV
      linarith
  have pts := sum_le_sum pt
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', if_pos (mem_range.mpr (by omega)),
    ← mul_sum] at pts
  have g0 : ∑ i ∈ range (k+3), L (i+3) * (w (i+3) - V (i+3)) =
      L 3 * (w 3 - V 3) + L 4 * (w 4 - V 4) := by
    rw [show k+3 = k+1+1+1 by omega, sum_range_succ', sum_range_succ']
    rw [sum_eq_zero fun i _ => by rw [high (i+1+1+3) (by omega)]; ring]
    norm_num; ring
  have tot := total
  rw [s3, v0] at tot
  rw [g0] at pts
  rw [s3, hw0]
  rw [e3, e4, w3, w4] at pts
  rw [e1, e2, w1, w2]
  set η := η1+η2+η3+η4
  have T : ∑ i ∈ range (k+3), V (i+3) = 32*η - V 1 - V 2 := by linarith
  rw [T] at pts
  have q1 := mul_nonneg (by linarith : 0 ≤ 1 - b)
    (by linarith : 0 ≤ 16*η + 16*(η2+η3+η4) - (2*V 1 + V 2 + V (k+5)))
  have q2 := mul_nonneg (by linarith : 0 ≤ x + b - 2) (by linarith : 0 ≤ 3*η - V 1)
  have p1 := mul_nonneg h1 k1
  have p2 := mul_nonneg h2 k2
  have p3 := mul_nonneg h3 k3
  have p4 := mul_nonneg h4 k4
  linarith

end FangHuang
