module

public import Joined.TrialOrderLaw

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_positive_moment {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h) (X : Ω → ℤ) (hx : ∀ o, X o ∈ Icc l h)
    (P M : ℝ) (hP : 0 < P) (hM : 0 ≤ M)
    (ht : ∀ i ∈ Ioc l h, 0 < i →
      (𝔼 o, (if i ≤ X o then (1:ℝ) else 0)) * Real.exp (2*i/P) ≤ M) :
    (𝔼 o, (↑(X o).toNat : ℝ)^16) ≤ (Nat.factorial 16:ℝ)*(1+M)*P^16 := by
  let f (i : ℤ) := Real.exp ((i:ℝ)/P)
  let g (i : ℤ) := -Real.exp (-(i:ℝ)/P)
  let I := Ioc l h
  have he (o : Ω) : f (X o) - f 0 =
      ∑ i ∈ I, cutoffDifference (X o) i * (f i-f (i-1)) :=
    trial_window_weight_telescope l h (X o) hl hh (mem_Icc.mp (hx o)).1 (mem_Icc.mp (hx o)).2 f
  have hu : (𝔼 o, f (X o)) - f 0 ≤ M*(g h-g 0) := by
    rw [trial_window_weight_telescope l h h hl hh (hl.trans hh) le_rfl g,mul_sum]
    conv_lhs => rhs; rw [← expect_const (univ_nonempty : (univ : Finset Ω).Nonempty) (f 0)]
    rw [← expect_sub_distrib]
    simp_rw [he]
    rw [expect_sum_comm]
    apply sum_le_sum
    intro i hi
    rw [← expect_mul]
    have hi' := (mem_Ioc.mp hi).2
    have hf : 0 ≤ f i - f (i-1) := by unfold f; apply sub_nonneg.mpr; gcongr; omega
    by_cases h : 0 < i
    · have hg : 0 ≤ g i - g (i-1) := by
        unfold g
        apply sub_nonneg.mpr
        gcongr
        omega
      simp only [cutoffDifference,baseline,hi',↓reduceIte,not_le.mpr h,sub_zero,one_mul]
      have hstep : f i - f (i-1) = Real.exp (((i:ℝ)+(i-1))/P) * (g i - g (i-1)) := by
        unfold f g
        rw [neg_sub_neg,mul_sub,← Real.exp_add,← Real.exp_add,Int.cast_sub,Int.cast_one]
        congr 2 <;> ring
      rw [hstep,← mul_assoc]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (ht i hi h)) hg
      have hn : 0 ≤ 𝔼 o, (if i ≤ X o then (1:ℝ) else 0) :=
        expect_nonneg fun o _ => by split <;> norm_num
      gcongr
      linarith
    · simp only [cutoffDifference,baseline,hi',↓reduceIte,not_lt.mp h,sub_self,zero_mul,mul_zero]
      apply mul_nonpos_of_nonpos_of_nonneg _ hf
      refine le_trans (expect_le_expect (g := fun _ => (0:ℝ)) ?_) (expect_const univ_nonempty _).le
      intro o _
      split <;> norm_num
  have hf : (𝔼 o, f (X o)) ≤ 1+M := by
    simp only [f,g,Int.cast_zero,neg_zero,zero_div,Real.exp_zero] at hu ⊢
    nlinarith [mul_nonneg hM (Real.exp_pos (-(h:ℝ)/P)).le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _)) (by positivity))
  rw [mul_expect,expect_mul]
  apply expect_le_expect
  intro o _
  by_cases ho : 0 ≤ X o
  · have he' := Real.pow_div_factorial_le_exp _ (div_nonneg (show (0:ℝ) ≤ X o by exact_mod_cast ho) hP.le) 16
    rw [div_pow,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)] at he'
    rw [show ((X o).toNat:ℝ) = (X o:ℝ) by exact_mod_cast Int.toNat_of_nonneg ho]
    unfold f
    simpa only [mul_comm (Real.exp _)] using he'
  · rw [Int.toNat_of_nonpos (by omega),Nat.cast_zero,zero_pow (by decide : 16 ≠ 0)]
    unfold f
    positivity

end Window.Pairs
