module

public import Joined.NodeConditionalConcentration
public import Joined.NodeSquareException

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_pool_truncate {m N n k l b : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (I : Row n)
    (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ) I)
    (c : Fin n → ℝ) (K : ℕ) (h₀ u v t C T : ℝ) (ht : 0 < t)
    (hC : 0 < C) (hc : ∀ x, |c x| ≤ C)
    (hk : 0 < k) (hl : 0 < l) (hb : 2 ≤ b) (hm : b*k ≤ m) (hn : b*l ≤ N)
    (hQ : ((b*k:ℕ):ℝ)/m*(∑ x, c (σ x)^2) + ((b*l:ℕ):ℝ)/N*(∑ x, c (τ x)^2) ≤ T/4)
    (E : Finset (RowPair m N))
    (hres : ∀ U ∈ E, nodeResidual I c K b h₀ (embedParts σ τ U)/(b:ℝ) ∈ Set.Icc (u+t) (v-t)) :
    let S := productSlice m N (b*k) (b*l)
    ∃ G ⊆ S, G ⊆ E ∧ density S (· ∈ E) ≤ density S (· ∈ G) + Real.exp (-T/(2*C^2)) ∧
      ∀ U ∈ G, density (U.1.powersetCard k ×ˢ U.2.powersetCard l)
        (· ∈ nodeAtypical σ τ I c K k l h₀ u v) ≤ 2*T/((b:ℝ)*t^2) := by
  intro S
  let Q (X : RowPair m N) := (∑ x ∈ X.1, c (σ x)^2) + ∑ y ∈ X.2, c (τ y)^2
  let G := S.filter fun X => X ∈ E ∧ Q X ≤ T
  have he : G ⊆ E := fun X h => (mem_filter.mp h).2.1
  refine ⟨G,filter_subset _ _,he,?_,?_⟩
  · have h := node_square_exception hm hn (fun x => c (σ x)) (fun y => c (τ y)) C T hC
      (fun x => hc _) (fun y => hc _) hQ
    apply le_trans _ (add_le_add le_rfl h)
    change density S (· ∈ E) ≤ density S (· ∈ G) + density S (fun X => T < Q X)
    unfold density
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← Nat.cast_add]
    apply Nat.cast_le.mpr
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro X hx
    obtain ⟨hx,hXE⟩ := mem_filter.mp hx
    rcases le_or_gt (Q X) T with hX|hX
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,mem_filter.mpr ⟨hx,hXE,hX⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,hX⟩)
  · intro U hU
    apply (node_conditional_concentration σ τ I hin hout c K h₀ u v t ht hk hl hb U
      (mem_filter.mp hU).1 (hres U (he hU))).trans
    rw [node_embedded_sum σ τ I hin hout (fun i => c i ^ 2) U]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mem_filter.mp hU).2.2
      (by norm_num)) (by positivity)

end Window.Pairs
