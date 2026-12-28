module

public import Joined.LastTools.Moments
public import Joined.NodeBiasBound

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_bias_exp {m n : ℕ} (σ : Fin m ↪ Fin n) (c : Fin n → ℝ) (k : ℕ) (hk : k ≤ m)
    (t : ℝ) :
    Real.exp (t*(k*labelAverage univ (c ∘ σ))) ≤
      𝔼 X ∈ slice m k, Real.exp (t*∑ x ∈ X.map σ, c x) := by
  let a := t*(k*labelAverage univ (c ∘ σ))
  have hs : k ≤ (univ : Row m).card := by simpa
  have he : (𝔼 X ∈ slice m k, t*∑ x ∈ X.map σ, c x) = a := by
    rw [← mul_expect]
    simp only [sum_map]
    have h := LastTools.smean_linear hs (c ∘ σ)
    unfold a labelAverage
    rw [show (𝔼 X ∈ slice m k, ∑ x ∈ X, c (σ x)) = _ from h]
    ring
  have hne : (slice m k).Nonempty := powersetCard_nonempty.mpr hs
  calc
    _ = 𝔼 X ∈ slice m k, Real.exp a*((t*∑ x ∈ X.map σ, c x)-a+1) := by
      rw [← mul_expect,expect_add_distrib,expect_sub_distrib,he,expect_const hne,expect_const hne,
        sub_self,zero_add,mul_one]
    _ ≤ _ := by
      refine expect_le_expect fun X _ => ?_
      refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add,add_sub_cancel]

end Window.Pairs
