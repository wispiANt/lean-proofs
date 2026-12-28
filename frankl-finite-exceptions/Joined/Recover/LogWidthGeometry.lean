module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Joined.Window.Statements

@[expose] public section

namespace Window.Recover

/-- The odds of a cut relative to the optimal cut, in its equivalent
form as the ratio of the two positive terms in the barrier. -/
theorem cut_odds_eq {n j t u : ℝ} (hn : 0 < n) (hj : 0 < j) (hjn : j < n)
    (ht : 0 < t) (hu : 0 ≤ u) :
    let w := n*t/(2*t+u)
    ((t+u)*(j/n))/(t*(1-j/n)) = j*(n-w)/(w*(n-j)) := by
  dsimp only
  have htu : 0 < 2*t+u := by linarith
  have hnj : 0 < n-j := sub_pos.mpr hjn
  have hcut : 0 < 1-j/n := sub_pos.mpr ((div_lt_one hn).mpr hjn)
  field_simp [hn.ne',ht.ne',htu.ne',hnj.ne',hcut.ne']
  ring

/-- The scalar identity in (9.1), expressed in the two positive contributions
to the bridge barrier. -/
theorem cut_standardized_ratio {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    let y := B/A
    (A+B)/(2*Real.sqrt (A*B)) = (Real.sqrt y+(Real.sqrt y)⁻¹)/2 ∧
      1 ≤ (Real.sqrt y+(Real.sqrt y)⁻¹)/2 := by
  dsimp only
  have hP : 0 < Real.sqrt (A*B) := Real.sqrt_pos.2 (mul_pos hA hB)
  have hy : 0 < Real.sqrt (B/A) := Real.sqrt_pos.2 (div_pos hB hA)
  have hd : Real.sqrt (B/A)*Real.sqrt (A*B) = B := by
    rw [← Real.sqrt_mul (div_nonneg hB.le hA.le), show B/A*(A*B)=B^2 by
      field_simp [hA.ne']]
    exact Real.sqrt_sq hB.le
  have hd' : (Real.sqrt (B/A))⁻¹*Real.sqrt (A*B)=A := by
    calc
      _ = (Real.sqrt (B/A))⁻¹ *
          (Real.sqrt (B/A)*Real.sqrt (A*B))*Real.sqrt (B/A)/Real.sqrt (B/A)^2 := by
            field_simp [hy.ne']
      _ = B/(B/A) := by
        rw [hd, Real.sq_sqrt (div_nonneg hB.le hA.le)]
        field_simp [hy.ne']
      _ = A := by field_simp [hA.ne',hB.ne']
  constructor
  · apply (div_eq_iff (mul_ne_zero (by norm_num) hP.ne')).mpr
    nlinarith only [hd, hd']
  · have h := sq_nonneg (Real.sqrt (B/A)-1)
    apply le_of_mul_le_mul_right _ hy
    rw [div_mul_eq_mul_div, add_mul, inv_mul_cancel₀ hy.ne']
    nlinarith only [h]

/-- The bridge correlation changes by at most the logarithmic odds mismatch. -/
theorem cut_correlation_lower {y : ℝ} (hy : 0 < y) :
    1-|Real.log y| ≤ min y y⁻¹ := by
  have h₁ := Real.add_one_le_exp (Real.log y)
  have h₂ := Real.add_one_le_exp (-Real.log y)
  rw [Real.exp_log hy] at h₁
  rw [Real.exp_neg, Real.exp_log hy] at h₂
  exact le_min (by linarith only [h₁,neg_abs_le (Real.log y)])
    (by linarith only [h₂,le_abs_self (Real.log y)])

end Window.Recover
