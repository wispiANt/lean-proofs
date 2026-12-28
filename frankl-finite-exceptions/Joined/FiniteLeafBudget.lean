module

public import Joined.FiniteLeafRisk

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem finite_leaf_budget {ι Ω : Type*} (leaves : Finset ι) (triple : ι → Bool)
    (s : Finset Ω) (mass : Ω → ℝ) (Λ : ι → Ω → Type*) [∀ i x, Fintype (Λ i x)]
    (w G : ∀ i x, Λ i x → ℝ) (h c A S P r : ℝ)
    (hh : 2 ≤ h) (hh' : h ≤ 3) (hc : 0 ≤ c) (hA : 1 ≤ A) (hS : 0 ≤ S) (hP : 0 ≤ P)
    (hm : ∀ x ∈ s, 0 ≤ mass x) (hu : ∑ x ∈ s, mass x = 1)
    (hw : ∀ i ∈ leaves, ∀ x ∈ s, (∀ y, 0 ≤ w i x y) ∧ ∑ y, w i x y = 1)
    (hr : (leaves.card:ℝ) ≤ r) (ht : (leaves.filter fun i => triple i).card ≤ 1)
    (hb : ∀ i ∈ leaves, let t : ℝ := if triple i then 16 else 3;
      let B := if triple i then P else S
      ∑ x ∈ s, mass x*(∑ y, w i x y * |G i x y|^t) ≤ A*B^t) :
    (∑ i ∈ leaves, ∑ x ∈ s, mass x * finiteEnergy univ (w i x) (G i x) h c) ≤
      (4*(1+c)*A)*(r*S^2 + P^2) := by
  let T := 4*(1+c)*A
  have ha : 0 < A := by linarith
  have hT : 0 ≤ T := by unfold T; positivity
  calc
    _ ≤ ∑ i ∈ leaves, T*(S^2 + if triple i then P^2 else 0) := by
      refine sum_le_sum fun i hi => ?_
      let t : ℝ := if triple i then 16 else 3
      let B := if triple i then P else S
      have ht' : h ≤ t := by unfold t; split <;> linarith
      have hb' : 0 ≤ B := by unfold B; split <;> assumption
      refine (finite_leaf_risk s mass (Λ i) (w i) (G i) h c t A B hh ht' hc ha.le hb'
        hm hu (hw i hi) (hb i hi)).trans ?_
      have he : A^(2/t) ≤ A := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hA
          (show 2/t ≤ 1 by rw [div_le_one (by linarith : 0 < t)]; linarith)
      have hs : B^2 ≤ S^2 + if triple i then P^2 else 0 := by
        unfold B
        split <;> nlinarith
      unfold T
      exact mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) hs (sq_nonneg _) hT
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ hT
      exact add_le_add (mul_le_mul_of_nonneg_right hr (sq_nonneg _))
        (mul_le_of_le_one_left (sq_nonneg _) (by exact_mod_cast ht))

end Window.Pairs
