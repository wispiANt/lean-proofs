module

public import Joined.Tree.CurvatureSliceMoments

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace WindowTree

/-- Re-centering the coefficients on a conditional slice multiplies
the counting third absolute moment by at most eight. The bound is
uniform over the two kinds of hidden part in §24.6(2). -/
theorem conditional_centered_third_moment {α : Type*} (S : Finset α) (c : α → ℝ) :
    let μ := (∑ x ∈ S, c x)/(S.card : ℝ)
    (∑ x ∈ S, |c x-μ|^3) ≤ 8*∑ x ∈ S, |c x|^3 := by
  intro μ
  by_cases hS : S.Nonempty
  · let a := (∑ x ∈ S, |c x|)/(S.card : ℝ)
    have hsize : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
    have ha : 0 ≤ a := by dsimp only [a]; positivity
    have hm : |μ| ≤ a := by
      dsimp only [μ,a]
      rw [abs_div,abs_of_pos hsize]
      exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hsize.le
    have hcount : (S.card : ℝ)*a = ∑ x ∈ S, |c x| := by
      dsimp only [a]
      rw [mul_div_cancel₀ _ hsize.ne']
    have htail (x : α) : a^3+3*a^2*(|c x|-a) ≤ |c x|^3 := by
      have hh := mul_nonneg (sq_nonneg (|c x|-a)) (show 0 ≤ |c x|+2*a by positivity)
      linarith only [show |c x|^3-(a^3+3*a^2*(|c x|-a)) = (|c x|-a)^2*(|c x|+2*a) by ring, hh]
    have hj : (S.card : ℝ)*a^3 ≤ ∑ x ∈ S, |c x|^3 := by
      have hsum := sum_le_sum (s := S) (fun x _ => htail x)
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,
        ← hcount,sub_self,mul_zero,add_zero] at hsum
      exact hsum
    have hpoint (x : α) : |c x-μ|^3 ≤ 4*(|c x|^3+a^3) := by
      have ht : |c x-μ| ≤ |c x|+a := (abs_sub (c x) μ).trans (add_le_add le_rfl hm)
      refine (pow_le_pow_left₀ (abs_nonneg _) ht _).trans ?_
      have hh := mul_nonneg (sq_nonneg (|c x|-a)) (show 0 ≤ |c x|+a by positivity)
      linarith only [show 4*(|c x|^3+a^3)-(|c x|+a)^3 =
          3*((|c x|-a)^2*(|c x|+a)) by ring,hh]
    calc
      _ ≤ ∑ x ∈ S, 4*(|c x|^3+a^3) := sum_le_sum fun x _ => hpoint x
      _ = 4*((∑ x ∈ S, |c x|^3)+(S.card : ℝ)*a^3) := by
        rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
      _ ≤ _ := by linarith only [hj]
  · rw [not_nonempty_iff_eq_empty.mp hS]
    simp

/-- The conditional third-moment budget fluctuates by at most the
sampling fraction times the cube of the individual bound times the
total third moment. This supplies the raw bound for the normal
approximation on a random union or remaining part. -/
theorem conditional_cube_sum_fluctuation {α : Type*} (A : Finset α) (k : ℕ)
    (hk : k ≤ A.card) (c : α → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hC : ∀ x ∈ A, |c x| ≤ M) :
    let T := ∑ x ∈ A, |c x|^3
    smean A k (fun X => ((∑ x ∈ X, |c x|^3) - (k : ℝ)/A.card*T)^2) ≤
      ((k : ℝ)/A.card)*M^3*T := by
  intro T
  let C := Real.sqrt (M^3)
  let b (x : α) := Real.sqrt (|c x|^3)
  have hC₀ : 0 ≤ C := Real.sqrt_nonneg _
  have hb (x : α) (hx : x ∈ A) : |b x| ≤ C := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (pow_le_pow_left₀ (abs_nonneg _) (hC x hx) 3)
  have hsq (x : α) : (b x)^2 = |c x|^3 := Real.sq_sqrt (by positivity)
  have hsum : (∑ x ∈ A, |b x|^3) ≤ C*T := by
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [pow_succ, sq_abs, hsq]
    exact mul_le_mul_of_nonneg_left (hb x hx) (by positivity) |>.trans_eq (mul_comm _ _)
  have h := conditional_square_sum_fluctuation A k hk b C hC₀ hb
  simp only [hsq] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_)
  calc
    _ = ((k : ℝ)/A.card)*C^2*T := by ring
    _ = _ := by rw [Real.sq_sqrt (pow_nonneg hM 3)]

end WindowTree
