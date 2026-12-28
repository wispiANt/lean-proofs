module

public import Joined.NodeSafeShifted
public import Joined.Tree.EmbeddedBadPool

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def nodeStrip {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (I : Row n) (c : Fin n → ℝ) (K k l : ℕ) (h₀ lo hi : ℝ) (D : Family n) :=
  (productSlice m N k l).filter fun X => embedParts σ τ X ∉ D ∧
    lo ≤ nodeResidual I c K 1 h₀ (embedParts σ τ X) ∧
    nodeResidual I c K 1 h₀ (embedParts σ τ X) ≤ hi

noncomputable def nodeAtypical {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (I : Row n) (c : Fin n → ℝ) (K k l : ℕ) (h₀ lo hi : ℝ) :=
  (productSlice m N k l).filter fun X =>
    ¬ (lo ≤ nodeResidual I c K 1 h₀ (embedParts σ τ X) ∧
      nodeResidual I c K 1 h₀ (embedParts σ τ X) ≤ hi)

theorem node_missing_density {m N n k l : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (I : Row n) (c : Fin n → ℝ) (K : ℕ) (h₀ ε P lo hi u v : ℝ) (D : Family n)
    (hlo : lo ≤ u) (hhi : v ≤ hi) (hs : -ε*P/2 ≤ u)
    (U : RowPair m N) :
    let rows := U.1.powersetCard k ×ˢ U.2.powersetCard l
    density rows (· ∉ acceptedProductSlice σ τ (nodeSafeRows I c K h₀ ε P D) k l) ≤
      density rows (· ∈ nodeAtypical σ τ I c K k l h₀ u v) +
      density rows (· ∈ nodeStrip σ τ I c K k l h₀ lo hi D) := by
  intro rows
  unfold density
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro X hx
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  obtain ⟨h₁,h₂⟩ := mem_product.mp hx
  have hX : X ∈ productSlice m N k l := mem_product.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp h₁).2⟩,
     mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp h₂).2⟩⟩
  by_cases h : u ≤ nodeResidual I c K 1 h₀ (embedParts σ τ X) ∧
      nodeResidual I c K 1 h₀ (embedParts σ τ X) ≤ v
  · apply mem_union_right
    refine mem_filter.mpr ⟨hx,mem_filter.mpr ⟨hX,?_,hlo.trans h.1,h.2.trans hhi⟩⟩
    intro hd
    exact hn (mem_filter.mpr ⟨hX,mem_filter.mpr ⟨hd,by simpa only [Nat.cast_ofNat] using hs.trans h.1⟩⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨hx,mem_filter.mpr ⟨hX,h⟩⟩)

end Window.Pairs
