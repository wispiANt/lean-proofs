module

public import Joined.Tree.CurvatureTail

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowTree

private theorem fourth_tail_sum_of_two (u x y : ℝ) (hu : 0 ≤ u) :
    (if u < |x+y| then (x+y)^4 else 0) ≤
      16*((if u/2 < |x| then x^4 else 0)+(if u/2 < |y| then y^4 else 0)) := by
  have hnon (z : ℝ) : 0 ≤ (if u/2 < |z| then z^4 else 0) := by split <;> positivity
  have hdom (a b : ℝ) (h : |b| ≤ |a|) (h₀ : u < |a+b|) :
      (a+b)^4 ≤ 16*(if u/2 < |a| then a^4 else 0) := by
    have hab : |a+b| ≤ 2*|a| := (abs_add_le _ _).trans (by linarith)
    have ha : u/2 < |a| := by linarith only [hab,h₀]
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hab 4
    have he (z : ℝ) : |z|^4 = z^4 := by
      rw [show (4 : ℕ) = 2*2 by decide,pow_mul,pow_mul,sq_abs]
    rw [mul_pow,show (2 : ℝ)^4 = 16 by norm_num,he,he] at hpow
    exact (if_pos ha).symm ▸ hpow
  by_cases h : u < |x+y|
  · rw [if_pos h]
    rcases le_total |y| |x| with H | H
    · exact (hdom x y H h).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hnon y)) (by norm_num))
    · rw [add_comm x y] at h ⊢
      exact (hdom y x H h).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hnon x)) (by norm_num))
  · rw [if_neg h]
    exact mul_nonneg (by norm_num) (add_nonneg (hnon x) (hnon y))

/-- The fourth moment of the aggregate score outside a fixed
interval follows from that of either row at half its radius.
The coupling between the two scores may be arbitrary. -/
theorem curvature_aggregate_fourth_tail {Ω : Type*} (S : Finset Ω) (w X Y : Ω → ℝ)
    (u A B : ℝ) (hu : 0 ≤ u) (hw : ∀ x ∈ S, 0 ≤ w x)
    (hX : (∑ x ∈ S, w x*(if u/2 < |X x| then (X x)^4 else 0)) ≤ A)
    (hY : (∑ x ∈ S, w x*(if u/2 < |Y x| then (Y x)^4 else 0)) ≤ B) :
    (∑ x ∈ S, w x*(if u < |X x+Y x| then (X x+Y x)^4 else 0)) ≤ 16*(A+B) := by
  calc
    _ ≤ ∑ x ∈ S, 16*(w x*(if u/2 < |X x| then (X x)^4 else 0)+
        w x*(if u/2 < |Y x| then (Y x)^4 else 0)) := by
      refine sum_le_sum fun x hx => ?_
      have hh := mul_le_mul_of_nonneg_left (fourth_tail_sum_of_two u (X x) (Y x) hu) (hw x hx)
      exact hh.trans_eq (by ring)
    _ = _ := by rw [← mul_sum,sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hX hY) (by norm_num)

/-- The error from removing a bounded multiplier outside a
compact score interval has the quadratic-tail scale. This covers
a bounded smooth cutoff equal to one on the inner interval and
allows the constant in the growth of the Gaussian inverse. -/
theorem curvature_remove_smooth_weight {Ω : Type*} (S : Finset Ω) (w R v : Ω → ℝ)
    (g χ : ℝ → ℝ) (u C σ₂ M D K : ℝ) (hu : 0 < u) (hC : 0 ≤ C)
    (hσ : σ₂ ≤ u^2) (hM : 0 ≤ M) (hD : 0 ≤ D) (hK : 0 < K)
    (hw : ∀ x ∈ S, 0 ≤ w x)
    (hg : ∀ y, |g y| ≤ C*(y^2+σ₂))
    (hχ : ∀ y, χ y ∈ Set.Icc 0 1) (hχ₀ : ∀ y, |y| ≤ u → χ y = 1)
    (hR : (∑ x ∈ S, w x*(R x)^2) ≤ M*D)
    (hv : (∑ x ∈ S, w x*(if u < |v x| then (v x)^4 else 0)) ≤ M^3*D/K^2) :
    |∑ x ∈ S, w x*R x*(g (v x)-χ (v x)*g (v x))| ≤ 2*C*M^2*D/K := by
  let G (x : Ω) := if u < |v x| then (1-χ (v x))*g (v x) else 0
  have he (x : Ω) : (if u < |v x| then G x else 0) = g (v x)-χ (v x)*g (v x) := by
    by_cases h : u < |v x|
    · simp only [G,h,ite_true]; ring
    · simp only [G,h,ite_false,hχ₀ _ (le_of_not_gt h),one_mul,sub_self]
  have hb (x : Ω) (_ : x ∈ S) : |G x| ≤ (2*C)*(v x)^2 := by
    unfold G
    split_ifs with h
    · have hσv : σ₂ ≤ (v x)^2 := by
        rw [← sq_abs (v x)]
        exact hσ.trans (pow_le_pow_left₀ hu.le h.le 2)
      have hh := hχ (v x)
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hh.2)]
      have hp : (1-χ (v x))*|g (v x)| ≤ C*((v x)^2+σ₂) :=
        (mul_le_mul_of_nonneg_right (sub_le_self _ hh.1) (abs_nonneg _)).trans
          (by rw [one_mul]; exact hg _)
      exact hp.trans (by nlinarith only [mul_le_mul_of_nonneg_left hσv hC])
    · rw [abs_zero]; positivity
  simpa only [he] using
    curvature_remove_quadratic_tail S w R v G u (2*C) M D K (by positivity) hM hD hK hw hb hR hv

end WindowTree
