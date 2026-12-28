module

public import Joined.WindowMerge.OrderedCubic

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators
namespace WindowMerge

theorem average_kernel_error {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1)
    (K C Q E : I → J → ℝ) (m R B T V : ℝ) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hK : ∀ i j, |K i j-C i j*Q i j| ≤ R*E i j)
    (hQ : ∀ i j, |Q i j| ≤ B)
    (hE : (∑ i, w i*(𝔼 j, E i j)) ≤ T)
    (hC : (∑ i, w i*(𝔼 j, (C i j-m)^2)) ≤ V) :
    |(∑ i, w i*(𝔼 j, K i j))-m*(∑ i, w i*(𝔼 j, Q i j))| ≤
      R*T+Real.sqrt V*B := by
  let A i := 𝔼 j, |C i j-m|
  have ha : (∑ i, w i*A i) ≤ Real.sqrt V := by
    have hh := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => Real.sqrt (w i))
      (fun i => Real.sqrt (w i)*A i)
    simp only [mul_pow,← mul_assoc,← sq,Real.sq_sqrt (hw _),hm,Real.sqrt_one,one_mul] at hh
    refine hh.trans (Real.sqrt_le_sqrt ((sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      ?_ (hw i)).trans hC))
    simpa only [sq_abs] using average_square_bound (fun j => |C i j-m|)
  have he (i j) : |K i j-m*Q i j| ≤ R*E i j+|C i j-m| * B := by
    rw [show K i j-m*Q i j = (K i j-C i j*Q i j)+(C i j-m)*Q i j by ring]
    refine (abs_add_le _ _).trans (add_le_add (hK i j) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hQ i j) (abs_nonneg _)
  rw [mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, w i*(R*(𝔼 j, E i j)+A i*B) := by
      refine sum_le_sum fun i _ => ?_
      rw [mul_left_comm m,← mul_sub,abs_mul,abs_of_nonneg (hw i),mul_expect,← expect_sub_distrib]
      refine mul_le_mul_of_nonneg_left ((abs_expect_le _ _).trans
        ((expect_le_expect fun j _ => he i j).trans_eq ?_)) (hw i)
      rw [expect_add_distrib,← mul_expect,← expect_mul]
    _ = R*(∑ i, w i*(𝔼 j, E i j))+(∑ i, w i*A i)*B := by
      simp only [mul_add,sum_add_distrib,mul_left_comm (w _) R,← mul_assoc,← sum_mul]
      rw [mul_sum _ _ R]; simp only [mul_assoc]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hE hR) (mul_le_mul_of_nonneg_right ha hB)

theorem integral_product_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f g : X → ℝ) (M : ℝ)
    (hf : ∀ x, |f x| ≤ M) (hg : ∀ x, |g x| ≤ M) :
    |∫ x, f x*g x ∂μ| ≤ M^2 := by
  by_cases hi : Integrable (fun x => f x*g x) μ
  · refine (abs_integral_le_integral_abs).trans ?_
    have h (x) : |f x*g x| ≤ M^2 := by
      rw [abs_mul,sq]
      exact mul_le_mul (hf x) (hg x) (abs_nonneg _) ((abs_nonneg _).trans (hf x))
    simpa using integral_mono hi.abs (integrable_const (M^2)) h
  rw [integral_undef hi,abs_zero]
  exact sq_nonneg _
end WindowMerge
