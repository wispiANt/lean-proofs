module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

open scoped BigOperators

namespace WindowMerge

/-- Every centered indicator power of exponent at least one is
controlled by twice its Bernoulli variance. -/
theorem centered_indicator_power {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (F : Ω → Bool) (r : ℝ) (hr : 1 ≤ r)
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1) :
    let a := ∑ x, if F x then w x else 0
    (∑ x, w x*|(if F x then (1:ℝ) else 0)-a|^r) ≤ 2*a*(1-a) := by
  let a := ∑ x, if F x then w x else 0
  let b := ∑ x, if F x then 0 else w x
  have ha : 0 ≤ a := Finset.sum_nonneg fun x _ => by split <;> simp [hw x]
  have hb : 0 ≤ b := Finset.sum_nonneg fun x _ => by split <;> simp [hw x]
  have hab : a+b = 1 := by
    unfold a b
    rw [← Finset.sum_add_distrib,← hs]
    exact Finset.sum_congr rfl fun x _ => by cases F x <;> simp
  have ha₁ : a ≤ 1 := by linarith
  have hba : b = 1-a := by linarith
  have hba₀ : 0 ≤ 1-a := sub_nonneg.mpr ha₁
  have hba₁ : 1-a ≤ 1 := by linarith
  have h (x : Ω) :
      w x*|(if F x then (1:ℝ) else 0)-a|^r ≤
        (if F x then w x else 0)*(1-a)+(if F x then 0 else w x)*a := by
    cases hFx : F x
    · simp only [hFx,Bool.false_eq_true,ite_false,zero_sub,abs_neg,abs_of_nonneg ha,zero_mul,zero_add]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one ha ha₁ hr) (hw x)
    · simp only [hFx,ite_true,abs_of_nonneg hba₀,zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one hba₀ hba₁ hr) (hw x)
  change (∑ x, w x*|(if F x then (1:ℝ) else 0)-a|^r) ≤ _
  refine (Finset.sum_le_sum fun x _ => h x).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul]
  change a*(1-a)+b*a = _
  rw [hba]
  ring

end WindowMerge
