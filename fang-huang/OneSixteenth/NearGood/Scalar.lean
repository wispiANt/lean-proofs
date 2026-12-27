module
public import Mathlib

@[expose] public section


/-! # Scalar bounds for the near comparison, `n ≥ 60`

The inequalities (2), with `c = 3/4`,
in the form needed for the comparison of `near_good`. Here `N = n-2 ≥ 58`, `2 ≤ q ≤ N-2`,
`y = 1-2q/N`, `z = (Ny²-1)/(N-1)` and `b = max(|y|, 1/(N-1))` (for odd
`N` and `|y| = 1/N`, the envelope `max(|K₂|,|K₃|,1/(N-1))` can exceed `|y|`). -/
namespace FangHuang.NG

/-- `x ≥ 3 - 3y + z`, from the two binomial coefficients before `C(N,q)`. -/
theorem x_lower (N q x y z r1 r2 : ℝ) (hN : 58 ≤ N) (hq : 2 ≤ q) (hqN : q + 2 ≤ N)
    (hy : y * N = N - 2*q) (hz : z * (N-1) = N * y^2 - 1)
    (hr1 : r1 * (N-q+1) = q) (hr2 : r2 * ((N-q+1)*(N-q+2)) = q*(q-1))
    (hx : 1 + 2*r1 + 2*r2 ≤ x) :
    0 ≤ 1 - 2*y + z ∧ 3 - 3*y + z ≤ x := by
  have hNN : 0 < N*(N-1) := by nlinarith
  have E : (1 - 2*y + z) * (N*(N-1)) = 4*q*(q-1) := by
    have : N^2*y^2 = (N-2*q)^2 := by rw [← hy]; ring
    linear_combination (-2*(N-1)) * hy + N * hz + this
  have Y : (1 - y) * (N*(N-1)) = 2*q*(N-1) := by linear_combination (-(N-1)) * hy
  have r1p : 0 ≤ r1 := by
    by_contra h; push Not at h; nlinarith
  have r2p : 0 ≤ r2 := by
    by_contra h; push Not at h
    have : 0 < (N-q+1)*(N-q+2) := by nlinarith
    nlinarith
  have B1 : q*(N+q-2) ≤ r1 * (N*(N-1)) := by
    have : r1 * (N*(N-1)) - q*(N+q-2) = r1 * ((q-1)*(q-2)) := by
      linear_combination (N+q-2) * hr1
    nlinarith [mul_nonneg r1p (mul_nonneg (by linarith : (0:ℝ) ≤ q-1) (by linarith : (0:ℝ) ≤ q-2))]
  have B2 : q*(q-1) ≤ r2 * (N*(N-1)) := by
    have : r2 * (N*(N-1)) - q*(q-1) = r2 * ((q-2)*(2*N-q+1)) := by
      linear_combination hr2
    nlinarith [mul_nonneg r2p (mul_nonneg (by linarith : (0:ℝ) ≤ q-2) (by linarith : (0:ℝ) ≤ 2*N-q+1))]
  constructor
  · have : 0 ≤ (1 - 2*y + z) * (N*(N-1)) := by rw [E]; nlinarith
    exact nonneg_of_mul_nonneg_left this hNN
  · have : (3 - 3*y + z) * (N*(N-1)) ≤ (1 + 2*r1 + 2*r2) * (N*(N-1)) := by nlinarith
    exact (le_of_mul_le_mul_right this hNN).trans hx

/-- The scalar inequalities used by the comparison. -/
theorem scalar (N q x y z b : ℝ) (hN : 58 ≤ N) (hq : 2 ≤ q) (hqN : q + 2 ≤ N)
    (hy : y * N = N - 2*q) (hz : z * (N-1) = N * y^2 - 1)
    (he : 0 ≤ 1 - 2*y + z) (hx1 : 3 - 3*y + z ≤ x)
    (hx2 : N + 1 ≤ 2*q → 1 + 2*(2*q-N) ≤ x) (hpar : N + 1 ≤ 2*q ∨ 2*q ≤ N)
    (hb : b = max |y| (1/(N-1))) :
    b ≤ 1 ∧ 2 ≤ x + b ∧ 0 ≤ x + 2 + 12*y + 4*z - 19*b ∧ 0 ≤ 5*x + 8*y - 10 - 3*b ∧
      0 ≤ 9*x + 4*y + 4*z - 14 - 3*b ∧ 0 ≤ 13*x + 16*y - 26 - 3*b := by
  have hN1 : 0 < N - 1 := by linarith
  set β := 1/(N-1) with hβ
  have β0 : 0 < β := by positivity
  have β1 : β ≤ 1/57 := by rw [hβ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have βe : β * (N-1) = 1 := by rw [hβ]; field_simp
  have zl : -β ≤ z := by
    have : -1 ≤ z * (N-1) := by rw [hz]; nlinarith [sq_nonneg y]
    nlinarith
  have hy1 : y ≤ 1 := by nlinarith
  have hy2 : -1 ≤ y := by nlinarith
  have bβ : β ≤ b := hb ▸ le_max_right _ _
  have by' : |y| ≤ b := hb ▸ le_max_left _ _
  have bc : b = |y| ∨ b = β := by
    rcases le_total |y| β with h | h
    · right; rw [hb, max_eq_right h]
    · left; rw [hb, max_eq_left h]
  have b1 : b ≤ 1 := by
    rcases bc with h | h <;> rw [h]
    · exact abs_le.mpr ⟨hy2, hy1⟩
    · linarith
  rcases hpar with hB | hA
  · -- y < 0
    have yn : y * N ≤ -1 := by linarith
    have yneg : y < 0 := by nlinarith
    have ay : |y| = -y := abs_of_neg yneg
    have hx := hx2 hB
    have xl : 1 - 2*(y*N) ≤ x := by linarith
    have yb : -y ≤ b := ay ▸ by'
    refine ⟨b1, by linarith, ?_, ?_, ?_, ?_⟩ <;> rcases bc with h | h
    all_goals first
      | (rw [h, ay]; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ N - 58) (by linarith : (0:ℝ) ≤ -y)])
      | (rw [h]; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ N - 58) (by linarith : (0:ℝ) ≤ -y)])
  · -- y ≥ 0
    have yp : 0 ≤ y := by nlinarith
    have ay : |y| = y := abs_of_nonneg yp
    have yb : y ≤ b := ay ▸ by'
    refine ⟨b1, by linarith, ?_, ?_, ?_, ?_⟩ <;> rcases bc with h | h
    all_goals first
      | (rw [h, ay]; linarith)
      | (rw [h]; have : y ≤ β := by rw [← ay, ← h]; exact by'
         linarith)

/-- `|K₂| ≤ b` and `|K₃| ≤ b`, where `(N-1)K₂ = Ny²-1` and `(N-2)K₃ = NyK₂ - 2y`. -/
theorem k23_le (N y k2 k3 b : ℝ) (hN : 58 ≤ N) (hy1 : |y| ≤ 1)
    (h2 : (N-1) * k2 = N * y^2 - 1) (h3 : (N-2) * k3 = N * y * k2 - 2*y)
    (hb : b = max |y| (1/(N-1))) : |k2| ≤ b ∧ |k3| ≤ b := by
  have hN1 : 0 < N - 1 := by linarith
  have yb : |y| ≤ b := hb ▸ le_max_left _ _
  have βb : 1/(N-1) ≤ b := hb ▸ le_max_right _ _
  have βe : (N-1) * (1/(N-1)) = 1 := by field_simp
  have a0 := abs_nonneg y
  have ysq : y^2 = |y|^2 := (sq_abs y).symm
  constructor
  · have : |(N-1) * k2| ≤ (N-1) * b := by
      rw [h2, abs_le]
      constructor
      · nlinarith [sq_nonneg y]
      · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - |y|) (by nlinarith : 0 ≤ N*|y| + 1)]
    rw [abs_mul, abs_of_pos hN1] at this
    exact le_of_mul_le_mul_left this hN1
  · have hN2 : 0 < (N-1)*(N-2) := by nlinarith
    have e : (N-1)*(N-2) * k3 = y * (N^2*y^2 - 3*N + 2) := by
      linear_combination (N-1) * h3 + N*y * h2
    have m : |N^2*y^2 - 3*N + 2| ≤ (N-1)*(N-2) := by
      rw [abs_le]; constructor
      · nlinarith [sq_nonneg y]
      · have : y^2 ≤ 1 := by rw [ysq]; nlinarith
        nlinarith
    have : |(N-1)*(N-2) * k3| ≤ (N-1)*(N-2) * b := by
      rw [e, abs_mul]
      calc |y| * |N^2*y^2 - 3*N + 2| ≤ |y| * ((N-1)*(N-2)) := mul_le_mul_of_nonneg_left m a0
        _ ≤ (N-1)*(N-2) * b := by nlinarith
    rw [abs_mul, abs_of_pos hN2] at this
    exact le_of_mul_le_mul_left this hN2

end FangHuang.NG
