module

public import FixedProof.LargeT.Member
public import FixedProof.LargeT.Shares
public import FixedProof.LargeT.Small
public import FixedProof.LargeT.Low

@[expose] public section

open Finset
namespace LargeT

theorem side_in {a x θ Θ s ξ ε H : ℝ} (h j : ℕ) (θ0 : 0 ≤ θ) (θ1 : θ ≤ Θ) (a0 : 0 ≤ a) (x0 : 0 ≤ x) (s0 : 0 ≤ s)
    (hs : 1 - a + a * Real.exp θ ≤ Real.exp (θ * (1 - s * a) - ξ)) (hx : |x - a| ≤ ε)
    (hε : (Real.exp Θ + 2 * s * Θ) * ε ≤ ξ / 2) :
    (1 - x + x * Real.exp θ) ^ h * (Real.exp (θ * (j + h * (1 - s * (x + ε)) - s * H)))⁻¹ ≤
      Real.exp (θ * s * H) * Real.exp (-(θ * j)) * Real.exp (-(ξ / 2 * h)) := by
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans hx
  obtain ⟨e1, e2⟩ := abs_le.mp hx
  have E1 : 1 ≤ Real.exp θ := Real.one_le_exp θ0
  have E2 : Real.exp θ ≤ Real.exp Θ := Real.exp_le_exp.mpr θ1
  have h1 : 1 - x + x * Real.exp θ ≤ Real.exp (θ * (1 - s * a) - ξ + Real.exp Θ * ε) := by
    have h2 : 1 - x + x * Real.exp θ ≤ (1 - a + a * Real.exp θ) + Real.exp Θ * ε := by
      have : (x - a) * (Real.exp θ - 1) ≤ ε * Real.exp Θ :=
        mul_le_mul e2 (by linarith) (by linarith) ε0
      linarith
    have h3 : 1 ≤ Real.exp (θ * (1 - s * a) - ξ) := by
      refine le_trans ?_ hs; nlinarith
    have h4 := Real.add_one_le_exp (Real.exp Θ * ε)
    have h5 : 0 ≤ Real.exp Θ * ε := by positivity
    rw [Real.exp_add]; nlinarith
  calc _ ≤ Real.exp (θ * (1 - s * a) - ξ + Real.exp Θ * ε) ^ h * (Real.exp (θ * (j + h * (1 - s * (x + ε)) - s * H)))⁻¹ := by
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ h1 _) (by positivity)
        nlinarith
    _ = Real.exp (h * (-ξ + Real.exp Θ * ε + s * θ * (x - a + ε)) + (θ * s * H - θ * j)) := by
        rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (h * (-(ξ / 2)) + (θ * s * H - θ * j)) := by
        apply Real.exp_le_exp.mpr
        have h6 : s * θ * (x - a + ε) ≤ s * Θ * (2 * ε) := by
          refine mul_le_mul (by gcongr) (by linarith) (by linarith) (by have := θ0.trans θ1; positivity)
        have h7 : -ξ + Real.exp Θ * ε + s * θ * (x - a + ε) ≤ -(ξ / 2) := by linarith
        have := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg (α := ℝ) h)
        linarith
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem side_out {b y θ Θ s ξ ε H c : ℝ} (h j : ℕ) (hc : 0 < c) (θ0 : 0 ≤ θ) (θ1 : θ ≤ Θ) (b0 : 0 ≤ b) (b1 : b ≤ 1 - c)
    (y0 : 0 ≤ y) (y1 : y ≤ 1) (s0 : 0 ≤ s)
    (hs : 1 - b + b * Real.exp (-θ) ≤ Real.exp (-(θ * (1 - s * b)) - ξ)) (hy : |y - b| ≤ ε)
    (hε : (1 / c + 2 * s * Θ) * ε ≤ ξ / 2) :
    (1 - y + y * Real.exp (-θ)) ^ h * (Real.exp (-θ * (-j + h * (1 - s * (y - ε)) + s * H)))⁻¹ ≤
      Real.exp (θ * s * H) * Real.exp (-(θ * j)) * Real.exp (-(ξ / 2 * h)) := by
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans hy
  obtain ⟨e1, e2⟩ := abs_le.mp hy
  have E0 := Real.exp_pos (-θ)
  have E1 : Real.exp (-θ) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have h1 : 1 - y + y * Real.exp (-θ) ≤ Real.exp (-(θ * (1 - s * b)) - ξ + 1 / c * ε) := by
    have h2 : 1 - y + y * Real.exp (-θ) ≤ (1 - b + b * Real.exp (-θ)) + ε := by
      have : (b - y) * (1 - Real.exp (-θ)) ≤ ε * 1 :=
        mul_le_mul (by linarith) (by linarith) (by linarith) ε0
      linarith
    have h3 : c ≤ Real.exp (-(θ * (1 - s * b)) - ξ) := by
      refine le_trans ?_ hs; have := mul_nonneg b0 E0.le; linarith
    have h4 := Real.add_one_le_exp (1 / c * ε)
    have h5 : c * (1 / c * ε) = ε := by field_simp
    have h6 : 0 ≤ 1 / c * ε := by positivity
    rw [Real.exp_add]; nlinarith
  calc _ ≤ Real.exp (-(θ * (1 - s * b)) - ξ + 1 / c * ε) ^ h * (Real.exp (-θ * (-j + h * (1 - s * (y - ε)) + s * H)))⁻¹ := by
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ h1 _) (by positivity)
        nlinarith
    _ = Real.exp (h * (-ξ + 1 / c * ε + s * θ * (b - y + ε)) + (θ * s * H - θ * j)) := by
        rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (h * (-(ξ / 2)) + (θ * s * H - θ * j)) := by
        apply Real.exp_le_exp.mpr
        have h6 : s * θ * (b - y + ε) ≤ s * Θ * (2 * ε) := by
          refine mul_le_mul (by gcongr) (by linarith) (by linarith) (by have := θ0.trans θ1; positivity)
        have h7 : -ξ + 1 / c * ε + s * θ * (b - y + ε) ≤ -(ξ / 2) := by linarith
        have := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg (α := ℝ) h)
        linarith
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem odds_near {a b x y e : ℝ} (a0 : 0 < a) (a1 : a < 1) (b0 : 0 < b) (b1 : b < 1) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 4)
    (ha : |x - a| ≤ e * a) (ha' : |x - a| ≤ e * (1 - a)) (hb : |y - b| ≤ e * b) (hb' : |y - b| ≤ e * (1 - b)) :
    0 ≤ y * (1 - x) / (x * (1 - y)) ∧
    y * (1 - x) / (x * (1 - y)) ≤ b * (1 - a) / (a * (1 - b)) * Real.exp (8 * e) := by
  obtain ⟨-, h1⟩ := abs_le.mp ha; obtain ⟨h2, -⟩ := abs_le.mp ha
  obtain ⟨h3, -⟩ := abs_le.mp ha'; obtain ⟨-, h3'⟩ := abs_le.mp ha'
  obtain ⟨h5', h4⟩ := abs_le.mp hb
  obtain ⟨-, h5⟩ := abs_le.mp hb'
  have a1' : 0 < 1 - a := by linarith
  have b1' : 0 < 1 - b := by linarith
  have q : 0 < 1 - e := by linarith
  have x0 : (1 - e) * a ≤ x := by linarith
  have y0 : (1 - e) * (1 - b) ≤ 1 - y := by linarith
  have x0' : 0 < x := lt_of_lt_of_le (by positivity) x0
  have y0' : 0 < 1 - y := lt_of_lt_of_le (by positivity) y0
  have x2 : 0 ≤ 1 - x := by nlinarith
  have y2 : 0 ≤ y := by nlinarith
  refine ⟨by positivity, ?_⟩
  have h6 : (1 + e) / (1 - e) ≤ Real.exp (4 * e) := by
    rw [div_le_iff₀ q]; have := Real.add_one_le_exp (4 * e); nlinarith
  calc y * (1 - x) / (x * (1 - y)) ≤ ((1 + e) * b * ((1 + e) * (1 - a))) / ((1 - e) * a * ((1 - e) * (1 - b))) := by
        apply div_le_div₀ (by positivity) _ (by positivity) _
        · exact mul_le_mul (by linarith) (by linarith) x2 (by positivity)
        · exact mul_le_mul x0 y0 (by positivity) x0'.le
    _ = b * (1 - a) / (a * (1 - b)) * ((1 + e) / (1 - e)) ^ 2 := by field_simp
    _ ≤ b * (1 - a) / (a * (1 - b)) * Real.exp (4 * e) ^ 2 := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul]; congr 2; push_cast; ring

end LargeT
