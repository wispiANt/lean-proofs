module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Joined.WindowMerge.TiltedDensityExchange

@[expose] public section

namespace WindowMerge

/-- A relative error in the one-exchange ratio gives a quadratic
error for its logarithm on the clip where the ratio stays near one. -/
theorem log_exchange_ratio_error (A B q m ε : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hε : 0 ≤ ε) (he : |B/A-(1-q*m)| ≤ ε) (hc : |q*m|+ε ≤ 1/2) :
    |Real.log B-Real.log A+q*m| ≤ 2*(|q*m|+ε)^2+ε := by
  let x := 1-B/A
  have hx : |x| ≤ |q*m|+ε := by
    have he' : x = q*m+(1-q*m-B/A) := by dsimp [x]; ring
    rw [he']
    exact (abs_add_le _ _).trans (add_le_add (le_refl _)
      (by rwa [abs_sub_comm (1-q*m) (B/A)]))
  have hx₀ : |x| < 1 := hx.trans_lt (hc.trans_lt (by norm_num))
  have H := Real.abs_log_sub_add_sum_range_le hx₀ 1
  have H' : |x+Real.log (1-x)| ≤ 2*|x|^2 := by
    have hd : 1/2 ≤ 1-|x| := by linarith only [hx,hc]
    have hd' : 0 < 1-|x| := by linarith
    norm_num [Finset.sum_range_succ,Finset.sum_range_zero] at H
    refine H.trans ((div_le_iff₀ hd').2 ?_)
    rw [sq_abs]
    nlinarith only [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*x^2)]
  have hratio : 1-x = B/A := by dsimp [x]; ring
  have he' : |q*m-x| ≤ ε := by dsimp [x]; convert he using 1 <;> ring
  rw [← Real.log_div hB.ne' hA.ne']
  have hh : Real.log (B/A)+q*m = (x+Real.log (1-x))+(q*m-x) := by rw [hratio]; ring
  rw [hh]
  refine (abs_add_le _ _).trans ((add_le_add H' he').trans ?_)
  have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx 2)
    (show (0:ℝ) ≤ 2 by norm_num)
  exact add_le_add hpow (le_refl ε)

/-- Combining a marked-position error with a local exchange ratio
bounds the logarithmic exchange increment used in the density
concentration argument. -/
theorem log_exchange_marked_ratio (A B q m m₀ e r : ℝ) (hA : 0 < A) (hB : 0 < B)
    (he₀ : 0 ≤ e) (hr₀ : 0 ≤ r) (hm₀ : 0 ≤ m₀)
    (hmark : |m-m₀| ≤ e*m₀)
    (hratio : |B/A-(1-q*m)| ≤ r*|q| * m₀)
    (hc : |q*m₀|+(r+e)*|q| * m₀ ≤ 1/2) :
    |Real.log B-Real.log A+q*m₀| ≤
      2*(|q*m₀|+(r+e)*|q| * m₀)^2+(r+e)*|q| * m₀ := by
  have he : 0 ≤ (r+e)*|q| * m₀ := by positivity
  have hr : |B/A-(1-q*m₀)| ≤ (r+e)*|q| * m₀ := by
    have hh : B/A-(1-q*m₀) = (B/A-(1-q*m))-q*(m-m₀) := by ring
    rw [hh,sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg,abs_mul]
    exact (add_le_add hratio (mul_le_mul_of_nonneg_left hmark (abs_nonneg _))).trans_eq (by ring)
  exact log_exchange_ratio_error A B q m₀ _ hA hB he hr hc

end WindowMerge
