module

public import Joined.NodeCentered

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def nodeBias {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (F : Row n) (c : Fin n → ℝ) (K g : ℕ) (i : ℤ) : ℝ :=
  ((K:ℝ)+i)*labelAverage univ (c ∘ σ) +
  (((g-F.card:ℕ):ℝ)-i)*labelAverage univ (c ∘ τ) + ∑ x ∈ F, c x

theorem node_bias_bound {m N n K g : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (F : Row n) (c : Fin n → ℝ) (i l h : ℤ) (hl : l ≤ i) (hh : i ≤ h) :
    nodeBias σ τ F c K g i ≤ max (nodeBias σ τ F c K g l) (nodeBias σ τ F c K g h) := by
  unfold nodeBias
  by_cases he : labelAverage univ (c ∘ σ) ≤ labelAverage univ (c ∘ τ)
  · apply le_max_of_le_left
    linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (show (l:ℝ) ≤ i by exact_mod_cast hl))]
  · apply le_max_of_le_right
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge he)
      (sub_nonneg.mpr (show (i:ℝ) ≤ h by exact_mod_cast hh))]

end Window.Pairs
