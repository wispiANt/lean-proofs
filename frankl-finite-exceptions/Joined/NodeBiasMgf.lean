module

public import Joined.NodeBiasExp

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_bias_mgf {m N n K g k l : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (F : Row n) (c : Fin n → ℝ) (t : ℝ) (i : ℤ)
    (hd : Disjoint (univ.map σ) (univ.map τ)) (hf : Disjoint (univ.map σ ∪ univ.map τ) F)
    (hk : k ≤ m) (hl : l ≤ N) (hi : (k:ℤ) = K+i) (hj : (l:ℤ) = (↑(g-F.card:ℕ):ℤ)-i) :
    Real.exp (t*nodeBias σ τ F c K g i) ≤
      𝔼 X ∈ slice m k, 𝔼 U ∈ slice N l,
        Real.exp (t*∑ x ∈ embedParts σ τ (X,U) ∪ F, c x) := by
  have he (X : Row m) (U : Row N) :
      (∑ x ∈ embedParts σ τ (X,U) ∪ F, c x) =
        (∑ x ∈ X.map σ, c x)+(∑ x ∈ U.map τ, c x)+∑ x ∈ F, c x := by
    have h₁ : X.map σ ⊆ univ.map σ := map_subset_map.mpr (subset_univ _)
    have h₂ : U.map τ ⊆ univ.map τ := map_subset_map.mpr (subset_univ _)
    rw [embedParts,sum_union (hf.mono_left (union_subset_union h₁ h₂)),sum_union (hd.mono h₁ h₂)]
  have h₁ : (k:ℝ) = K+(i:ℝ) := by exact_mod_cast hi
  have h₂ : (l:ℝ) = ((g-F.card:ℕ):ℝ)-(i:ℝ) := by exact_mod_cast hj
  simp only [he,nodeBias,← h₁,← h₂,mul_add,Real.exp_add,← expect_mul,← mul_expect]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (node_bias_exp σ c k hk t)
    (node_bias_exp τ c l hl t) (Real.exp_pos _).le
    (expect_nonneg fun _ _ => (Real.exp_pos _).le)) (Real.exp_pos _).le

end Window.Pairs
