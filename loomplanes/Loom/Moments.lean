module
public import Mathlib.Tactic
public section

namespace LoomMoments

theorem local_slack (r k : ℝ) (hr : 3 ≤ r) (hk : 2 ≤ k) (hkr : k ≤ r) :
    let δ := (r-1)/r
    (r-1)*(δ+r-k+δ/(k-1))+(r+1)*k*δ ≤ (r+2)*(r-1) := by
  dsimp
  have r0 : 0 < r := by linarith
  have k0 : 0 < k-1 := by linarith
  field_simp
  linarith only [show 0 ≤ (r-1)*(k-2)*(r-k) from
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)]

theorem plane_gap (r : ℝ) (hr : 3 ≤ r) :
    let δ := (r-1)/r
    let t := r-1+1/r
    (r^2-2*r+3)/((r-1)^2*(r+1)) < (2*r-1-t*δ)/r^2 := by
  dsimp
  have r0 : 0 < r := by linarith
  have r1 : 0 < r-1 := by linarith
  field_simp
  linarith only [show 0 < (2*r-1)*(r^3*(r-3)+(r-1)) from
    mul_pos (by linarith) (add_pos_of_nonneg_of_pos
      (mul_nonneg (by positivity) (by linarith)) r1)]

theorem envelope (r z : ℝ) (hr : 3 ≤ r) :
    2 * min (1-z) (r*(r-2)*z)/(r+1) - (r-3)*z ≤
      (r^2-2*r+3)/((r-1)^2*(r+1)) := by
  have r0 : 0 < r := by linarith
  have r1 : 0 < r-1 := by linarith
  have co : 0 < r^2-2*r+3 := by nlinarith [sq_nonneg (r-1)]
  by_cases h : 1-z ≤ r*(r-2)*z
  · rw [min_eq_left h]
    field_simp
    linarith only [mul_nonneg (show 0 ≤ r^2-2*r-1 by nlinarith)
      (sub_nonneg.mpr h)]
  · rw [min_eq_right (le_of_not_ge h)]
    field_simp
    linarith only [mul_nonneg co.le (sub_nonneg.mpr (le_of_not_ge h))]

/-- Compare (2), (3), (5), with P = m², B = δ B₀ and K = mtA. -/
theorem rigidity (r P B V S K E : ℝ) (hr : 3 ≤ r) (hp : 0 < P) (hv : 0 ≤ V)
    (hv' : V ≤ (r-1+1/r)*((r-1)/r))
    (h₁ : (r+1)*B ≤ P*V-S)
    (h₂ : (r+1)*B ≤ r*(r-2)*S)
    (h₃ : K-P*(2-2/r+(1+V)/r^2)*V ≤ E)
    (h₄ : E ≤ K-2*P*V-(r-3)*S+2*B) : V = 0 := by
  by_contra h
  have pos := mul_pos hp (lt_of_le_of_ne hv (Ne.symm h))
  have r0 : 0 < r := by linarith
  have rp : 0 < r+1 := by linarith
  let z := S / (P*V)
  have hz : z * (P*V) = S := div_mul_cancel₀ _ pos.ne'
  have hm : (r+1)*B ≤ min (1-z) (r*(r-2)*z)*(P*V) := by
    rw [min_mul_of_nonneg _ _ pos.le]
    apply le_min
    · linarith only [hz,h₁]
    · rw [mul_assoc, hz]
      exact h₂
  have hb : 2*B ≤ (2 * min (1-z) (r*(r-2)*z)/(r+1))*(P*V) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ rp]
    linarith only [hm]
  have gap := lt_of_le_of_lt (envelope r z hr) (plane_gap r hr)
  have bound : (2*r-1-(r-1+1/r)*((r-1)/r))/r^2 ≤ 2/r-(1+V)/r^2 := by
    field_simp at hv' ⊢
    linarith only [hv']
  have strict := mul_lt_mul_of_pos_right (lt_of_lt_of_le gap bound) pos
  rw [sub_mul, mul_assoc (r-3), hz] at strict
  linarith only [strict,hb,h₃,h₄]

end LoomMoments
