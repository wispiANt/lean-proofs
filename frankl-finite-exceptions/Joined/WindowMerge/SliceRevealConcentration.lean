module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Joined.WindowMerge.SliceRevealLipschitz

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- The centered reveal has an exponential bound with the
conditional second moment of the remaining scores as budget. -/
theorem slice_reveal_exponential {I : Type*} [Fintype I] (w F v : I → ℝ)
    (L τ θ : ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (hL : 0 ≤ L) (hτ : 0 ≤ τ) (hv : ∀ i, |v i| ≤ τ)
    (hF : ∀ i j, |F i-F j| ≤ L*|v i-v j|) (hθ : |θ| * (2*L*τ) ≤ 1) :
    let m := ∑ i, w i*F i
    (∑ i, w i*Real.exp (θ*(F i-m))) ≤ Real.exp (θ^2*L^2*(∑ i, w i*(v i)^2)) := by
  intro m
  obtain ⟨hb,hvar⟩ := slice_reveal_lipschitz_moments w F v L τ hw hn hL hτ hv hF
  have ht (i : I) : |θ*(F i-m)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hb i) (abs_nonneg θ)).trans hθ
  have he (i : I) : Real.exp (θ*(F i-m)) ≤ 1+θ*(F i-m)+θ^2*(F i-m)^2 := by
    have hh := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (ht i))
    rw [mul_pow] at hh
    linarith
  have hm : ∑ i, w i*(F i-m) = 0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hn,one_mul,m,sub_self]
  calc
    _ ≤ ∑ i, w i*(1+θ*(F i-m)+θ^2*(F i-m)^2) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i) (hw i)
    _ = 1+θ^2*(∑ i, w i*(F i-m)^2) := by
      simp only [mul_add,Finset.sum_add_distrib,mul_one,mul_left_comm (w _) θ,
        mul_left_comm (w _) (θ^2),← Finset.mul_sum,hn,hm,mul_zero,add_zero]
    _ ≤ 1+θ^2*L^2*(∑ i, w i*(v i)^2) := by
      rw [mul_assoc]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hvar (sq_nonneg _)) _
    _ ≤ _ := by rw [add_comm]; exact Real.add_one_le_exp _

/-- Unsigned Markov bound from the two exponential estimates. -/
theorem two_sided_exp_tail {Ω : Type*} [Fintype Ω] (w X : Ω → ℝ)
    (θ y C : ℝ) (hw : ∀ x, 0 ≤ w x) (hθ : 0 ≤ θ)
    (h₁ : (∑ x, w x*Real.exp (θ*X x)) ≤ Real.exp C)
    (h₂ : (∑ x, w x*Real.exp (θ*(-X x))) ≤ Real.exp C) :
    (∑ x, w x*(if y ≤ |X x| then 1 else 0)) ≤ 2*Real.exp (C-θ*y) := by
  have hp (x : Ω) : (if y ≤ |X x| then (1:ℝ) else 0) ≤
      Real.exp (-θ*y)*(Real.exp (θ*X x)+Real.exp (θ*(-X x))) := by
    split_ifs with h
    · have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hθ)
      have habs : Real.exp (θ*|X x|) ≤ Real.exp (θ*X x)+Real.exp (θ*(-X x)) := by
        by_cases hx : 0 ≤ X x
        · rw [abs_of_nonneg hx]
          exact le_add_of_nonneg_right (Real.exp_nonneg _)
        · rw [abs_of_nonpos (le_of_not_ge hx)]
          exact le_add_of_nonneg_left (Real.exp_nonneg _)
      exact ((mul_le_mul_of_nonneg_left (hh.trans habs) (Real.exp_nonneg _))).trans_eq' (by
        rw [← Real.exp_add,show -θ*y+θ*y = 0 by ring,Real.exp_zero])
    · positivity
  refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hp x) (hw x)).trans ?_
  simp_rw [mul_left_comm (w _) (Real.exp _),mul_add,Finset.sum_add_distrib,← Finset.mul_sum]
  have hh := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (Real.exp_nonneg (-θ*y))
  rw [← mul_add]
  refine hh.trans_eq ?_
  rw [← two_mul,mul_left_comm,← Real.exp_add]
  congr 1
  ring

end
end WindowMerge
