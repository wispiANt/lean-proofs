module

public import Joined.WindowMerge.ContinuousSplitIntegral

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Interval

namespace WindowMerge

noncomputable section

theorem start_cutoff_strict_step_ibp_integral {I : Type*} [Fintype I]
    (m : I → ℝ) (J : I → ℝ) (f₀ : ℝ) (b u X : ℝ) (hbX : b ≤ X) (hXu : X ≤ u)
    (hm : ∀ i, m i ∈ Icc b u)
    (W W' : ℝ → ℝ) (hd : ∀ a b, IntervalIntegrable W' volume a b → (∫ s in a..b, W' s) = W b-W a)
    (hi : IntervalIntegrable W' volume b u) :
    W X*(f₀+∑ i, if m i < X then J i else 0) =
      W b*f₀ +
      (∫ s in b..u, if s ≤ X then W' s*(f₀+∑ i, if m i < s then J i else 0) else 0) +
      ∑ i, if m i < X then W (m i)*J i else 0 := by
  classical
  have hbu := hbX.trans hXu
  let F (s : ℝ) := if s ≤ X then W' s*f₀ else 0
  let G (i : I) (s : ℝ) := if m i < s ∧ s ≤ X then W' s*J i else 0
  have he (s : ℝ) : (if s ≤ X then W' s*(f₀+∑ i, if m i < s then J i else 0) else 0) =
      F s+∑ i, G i s := by
    by_cases hs : s ≤ X
    · simp only [F,G,hs,and_true,if_true,mul_add,Finset.mul_sum,mul_ite,mul_zero]
    · simp only [F,G,hs,and_false,if_false,Finset.sum_const_zero,add_zero]
  have hF : F = (Iic X).indicator (fun s => W' s*f₀) := rfl
  have hG (i : I) : G i = (Ioc (m i) X).indicator (fun s => W' s*J i) := by
    funext s
    simp only [G,indicator_apply,mem_Ioc]
  have hFint : IntervalIntegrable F volume b u := by
    rw [hF,intervalIntegrable_iff_integrableOn_Ioc_of_le hbu]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hbu).1 (hi.mul_const f₀)).indicator measurableSet_Iic
  have hGint (i : I) : IntervalIntegrable (G i) volume b u := by
    rw [hG,intervalIntegrable_iff_integrableOn_Ioc_of_le hbu]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hbu).1 (hi.mul_const (J i))).indicator measurableSet_Ioc
  have hFval : (∫ s in b..u, F s) = (W X-W b)*f₀ := by
    have h := clipped_cutoff_primitive_integral W W' b X u hbX hXu hd hi
    have hf : F = fun s => (if s ≤ X then W' s else 0)*f₀ := by
      funext s
      simp only [F,ite_mul,zero_mul]
    rw [hf,intervalIntegral.integral_mul_const]
    congr 1
    linarith only [h]
  have hGval (i : I) : (∫ s in b..u, G i s) = if m i < X then (W X-W (m i))*J i else 0 := by
    rw [hG]
    by_cases h : m i < X
    · rw [if_pos h,intervalIntegral.integral_of_le hbu,integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr (Ioc_subset_Ioc (hm i).1 hXu),
        ← intervalIntegral.integral_of_le h.le,intervalIntegral.integral_mul_const]
      congr 1
      exact hd (m i) X
        (hi.mono_set (by simp only [uIcc_of_le hbu,uIcc_of_le h.le]; exact Icc_subset_Icc (hm i).1 hXu))
    · rw [if_neg h,Ioc_eq_empty h]
      simp
  simp_rw [he]
  have hAdd := intervalIntegral.integral_add hFint
    (IntervalIntegrable.sum Finset.univ (fun i _ => hGint i))
  simp only [Finset.sum_apply] at hAdd
  rw [hAdd,intervalIntegral.integral_finsetSum (fun i _ => hGint i),hFval]
  simp only [hGval,mul_add,Finset.mul_sum]
  have hsum : (∑ i, W X*(if m i < X then J i else 0)) =
      (∑ i, if m i < X then (W X-W (m i))*J i else 0) +
      ∑ i, if m i < X then W (m i)*J i else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [hsum]
  ring


/-- Integration by parts in the start variable for a step path with
strict marks. A jump at the cutoff is excluded from the jump sum.
The continuous term is the path multiplied by cutoff survival. -/
theorem start_cutoff_strict_step_ibp {I : Type*} [Fintype I]
    (m : I → ℝ) (J : I → ℝ) (f₀ : ℝ) (b u X : ℝ) (hbX : b ≤ X) (hXu : X ≤ u)
    (hm : ∀ i, m i ∈ Icc b u)
    (W W' : ℝ → ℝ) (hd : ∀ x, HasDerivAt W (W' x) x)
    (hi : IntervalIntegrable W' volume b u) :
    W X*(f₀+∑ i, if m i < X then J i else 0) =
      W b*f₀ +
      (∫ s in b..u, if s ≤ X then W' s*(f₀+∑ i, if m i < s then J i else 0) else 0) +
      ∑ i, if m i < X then W (m i)*J i else 0 := by
  exact start_cutoff_strict_step_ibp_integral m J f₀ b u X hbX hXu hm W W'
    (fun a b h => intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) h) hi

end
end WindowMerge
