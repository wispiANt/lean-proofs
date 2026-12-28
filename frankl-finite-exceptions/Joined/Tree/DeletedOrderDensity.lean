module

public import Joined.Tree.EmbeddedBadPool
public import Joined.Tree.InitialDeletionProduct

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

private theorem embedded_slice_expect {n m k : ℕ} (σ : Fin m ↪ Fin n)
    (f : Row n → ℝ) :
    (𝔼 X ∈ slice m k, f (X.map σ)) = 𝔼 X ∈ (univ.map σ).powersetCard k, f X := by
  rw [powersetCard_map,expect_eq_sum_div_card,expect_eq_sum_div_card,card_map,sum_map]
  rfl

set_option maxHeartbeats 650000 in
/-- The rejection probability used by the actual tree can only
decrease when an initial block is removed from the inside order.
The outside order and the two row sizes stay fixed. -/
theorem deleted_order_rejection_le {m m' N n k l : ℕ}
    (σ : Fin m ↪ Fin n) (σ' : Fin m' ↪ Fin n) (τ : Fin N ↪ Fin n)
    (D : Row n) (F : Family n) (hF : Shifted F) (hFsize : ∀ X ∈ F, X.card = k+l)
    (hmap : univ.map σ = univ.map σ' ∪ D)
    (hdis : Disjoint D (univ.map σ'))
    (hparts : Disjoint (univ.map σ) (univ.map τ))
    (hmin : ∀ x ∈ D, ∀ y ∈ univ.map σ', x < y)
    (hk : k ≤ m') (hl : l ≤ N) :
    density (productSlice m' N k l) (· ∉ acceptedProductSlice σ' τ F k l) ≤
      density (productSlice m N k l) (· ∉ acceptedProductSlice σ τ F k l) := by
  classical
  have hk' : k ≤ m := by
    have hsub : univ.map σ' ⊆ univ.map σ := by rw [hmap]; exact subset_union_left
    have hh := card_le_card hsub
    simpa only [card_map,card_univ,Fintype.card_fin] using (show k ≤ (univ.map σ).card from
      (by simpa only [card_map,card_univ,Fintype.card_fin] using hk : k ≤ (univ.map σ').card).trans hh)
  have hpos {t : ℕ} (e : Fin t ↪ Fin n) (ht : k ≤ t) :
      density (productSlice t N k l) (· ∉ acceptedProductSlice e τ F k l) =
        1-(𝔼 X ∈ (univ.map e).powersetCard k, 𝔼 Y ∈ (univ.map τ).powersetCard l,
          if X∪Y ∈ F then (1 : ℝ) else 0) := by
    let S := productSlice t N k l
    let f (X : RowPair t N) := if embedParts e τ X ∈ F then (1 : ℝ) else 0
    have hS₁ : (slice t k).Nonempty := powersetCard_nonempty.mpr (by simpa using ht)
    have hS₂ : (slice N l).Nonempty := powersetCard_nonempty.mpr (by simpa using hl)
    have hS : S.Nonempty := by
      obtain ⟨X,hX⟩ := hS₁
      obtain ⟨Y,hY⟩ := hS₂
      exact ⟨(X,Y),mem_product.mpr ⟨hX,hY⟩⟩
    have h₁ : density S (· ∉ acceptedProductSlice e τ F k l) = (𝔼 X ∈ S, (1-f X)) := by
      unfold density
      rw [expect_eq_sum_div_card]
      have he (X : RowPair t N) (hX : X ∈ S) :
          (if X ∉ acceptedProductSlice e τ F k l then (1 : ℝ) else 0) = 1-f X := by
        change X ∈ productSlice t N k l at hX
        simp only [acceptedProductSlice,mem_filter,hX,true_and,f]
        by_cases hx : embedParts e τ X ∈ F <;> simp [hx]
      rw [← sum_congr rfl he, ← sum_filter]
      simp
    rw [h₁,expect_sub_distrib,expect_const hS]
    congr 1
    unfold S productSlice
    rw [expect_product]
    let F' (X Y : Row n) := if X∪Y ∈ F then (1 : ℝ) else 0
    change (𝔼 X ∈ slice t k, 𝔼 Y ∈ slice N l, F' (X.map e) (Y.map τ)) =
      𝔼 X ∈ (univ.map e).powersetCard k, 𝔼 Y ∈ (univ.map τ).powersetCard l, F' X Y
    calc
      _ = 𝔼 X ∈ slice t k, 𝔼 Y ∈ (univ.map τ).powersetCard l, F' (X.map e) Y :=
        expect_congr rfl fun X _ => embedded_slice_expect τ (F' (X.map e))
      _ = _ := embedded_slice_expect e (fun X => 𝔼 Y ∈ (univ.map τ).powersetCard l, F' X Y)
  rw [hpos σ' hk,hpos σ hk']
  apply sub_le_sub_left
  rw [hmap]
  exact delete_initial_product_passing (univ.map σ') D (univ.map τ) F hF hFsize
    hdis (by rw [← hmap]; exact hparts) (by simpa only [card_map,card_univ,Fintype.card_fin] using hk) hmin

end WindowTree
