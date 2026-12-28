module

public import Joined.Tree.DesignatedSlotDisintegration
public import Joined.Tree.EmbeddedBadPool

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open scoped Pointwise in
theorem node_design_map {a m n : ℕ} (φ : Fin m ↪ Fin n) (A : Row m) (hA : Aᶜ.card = a) :
    ∃ σ : Equiv.Perm (Fin m) → Fin a ↪ Fin n, ∀ π,
      StrictMono (σ π) ∧ univ.map (σ π) = (π • Aᶜ).map φ ∧
      (∀ R ⊆ A, Disjoint (univ.map (σ π)) ((π • R).map φ)) ∧
      ∀ (k : ℕ) (f : Row n → ℝ), (𝔼 X ∈ slice a k, f (X.map (σ π))) =
        𝔼 X ∈ (π • Aᶜ).powersetCard k, f (X.map φ) := by
  let B (π : Equiv.Perm (Fin m)) := (π • Aᶜ).map φ
  have hb (π : Equiv.Perm (Fin m)) : (B π).card = a := by
    simp only [B,card_map,← image_smul]
    exact (card_image_of_injective _ π.injective).trans hA
  let σ (π : Equiv.Perm (Fin m)) := ((B π).orderEmbOfFin (hb π)).toEmbedding
  refine ⟨σ,?_⟩
  intro π
  have he : univ.map (σ π) = B π := map_orderEmbOfFin_univ _ _
  refine ⟨((B π).orderEmbOfFin (hb π)).strictMono,he,?_,?_⟩
  · intro R hR
    rw [he]
    unfold B
    rw [disjoint_map,← image_smul,← image_smul]
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,hij⟩ := mem_image.mp hy
    exact mem_compl.mp hi (hR (π.injective hij ▸ hj))
  · intro k f
    have h := congrArg (fun S : Row n => 𝔼 X ∈ S.powersetCard k, f X) he
    simp only [B,powersetCard_map,expect_eq_sum_div_card,card_map,sum_map] at h
    simp only [slice,expect_eq_sum_div_card]
    exact h

end Window.Pairs
