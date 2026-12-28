module

public import Joined.NodeEmbeddedSum
public import Joined.NodePoolChernoff

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_bottom_tail {m N n k l : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (I : Row n) (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ) I)
    (hk : k ≤ m) (hl : l ≤ N) (c : Fin n → ℝ) (C s L : ℝ) (q b : ℕ)
    (hc : ∑ x, c (σ x) = 0) (hd : ∑ x, c (τ x) = 0)
    (hC : ∀ x, |c x| ≤ C) (hs : s*C ≤ 1) (hs' : 0 ≤ s)
    (hV : s*((k:ℝ)/m*(∑ x, c (σ x)^2) + (l:ℝ)/N*(∑ x, c (τ x)^2)) ≤ b*L/4) :
    (𝔼 X ∈ productSlice m N k l,
      if q ≤ b ∧ (∑ x ∈ embedParts σ τ X, c x) < -(b:ℝ)*L/2 then (1:ℝ) else 0) ≤
      Real.exp (-s*b*L/4) := by
  let S := productSlice m N k l
  let E := S.filter fun X => q ≤ b ∧ (∑ x ∈ embedParts σ τ X, c x) < -(b:ℝ)*L/2
  have h := node_pool_chernoff hk hl (fun x => c (σ x)) (fun x => c (τ x)) C (-s)
    (s*(b*L/2)) hc hd (fun _ => hC _) (fun _ => hC _) (by rwa [abs_neg,abs_of_nonneg hs']) E (by
      intro X _ he
      have hh := (mem_filter.mp he).2.2
      rw [node_embedded_sum σ τ I hin hout c X] at hh
      rw [neg_mul,← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith) hs')
  unfold density at h
  rw [filter_mem_eq_inter,inter_eq_right.mpr (show E ⊆ S from filter_subset _ _)] at h
  rw [expect_indicator_eq]
  exact h.trans (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hV hs']))

end Window.Pairs
