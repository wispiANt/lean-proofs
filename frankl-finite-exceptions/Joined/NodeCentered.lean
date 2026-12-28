module

public import Joined.NodeTrialSingle
public import Joined.PairDefinitions

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def nodeCentered {m n : ℕ} (σ : Fin m ↪ Fin n) (c : Fin n → ℝ) (x : Fin m) : ℝ :=
  c (σ x) - labelAverage univ (c ∘ σ)

theorem node_centered {m n : ℕ} (σ : Fin m ↪ Fin n) (c : Fin n → ℝ) (I : Row n)
    (hin : univ.map σ ⊆ I) (hc : ∑ x ∈ I, c x = 0) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x, |c x| ≤ C) :
    let z := nodeCentered σ c
    (∑ x, z x) = 0 ∧ (∀ x, |z x| ≤ 2*C) ∧
      (∑ x, z x^2) ≤ ∑ x ∈ I, c x^2 ∧
      (m:ℝ)*|labelAverage univ (c ∘ σ)| ≤ (I \ univ.map σ).card*C := by
  intro z
  let a := labelAverage univ (c ∘ σ)
  have eq : (∑ x, c (σ x)) = (m:ℝ)*a := by
    simp only [a,labelAverage,card_univ,Fintype.card_fin,Function.comp_apply]
    by_cases hm : m = 0
    · subst m; simp
    rw [mul_div_cancel₀ _ (by exact_mod_cast hm)]
  have bd (U : Row n) : |∑ x ∈ U, c x| ≤ U.card*C := by
    exact (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_sum (fun x (_ : x ∈ U) => hbound x))
  have ha : |a| ≤ C := by
    have hu := bd (univ.map σ)
    rw [sum_map,card_map,card_univ,Fintype.card_fin,eq,abs_mul,Nat.abs_cast] at hu
    by_cases hm : m = 0
    · subst m; simpa [a,labelAverage] using hC
    exact le_of_mul_le_mul_left hu (by positivity)
  refine ⟨?_,?_,?_,?_⟩
  · simp only [z,nodeCentered,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,eq,a,sub_self]
  · intro x
    exact (abs_sub _ _).trans (by change |c (σ x)| + |a| ≤ _; linarith [hbound (σ x)])
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg hin (fun i _ _ => sq_nonneg (c i)))
    rw [sum_map]
    have he (x) : z x^2 = c (σ x)^2 - 2*a*c (σ x) + a^2 := by unfold z nodeCentered a; ring
    simp_rw [he,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,
      Fintype.card_fin,eq]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg a)]
  · have h := sum_sdiff (f := c) hin
    rw [hc,sum_map,eq] at h
    have hh := bd (I \ univ.map σ)
    rw [show (∑ x ∈ I \ univ.map σ, c x) = -((m:ℝ)*a) by linarith,abs_neg,abs_mul,Nat.abs_cast] at hh
    exact hh

end Window.Pairs
