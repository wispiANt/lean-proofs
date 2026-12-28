module

public import Joined.TrialUniformOrder

@[expose] public section

open Finset
open scoped BigOperators

namespace Window.Pairs

private theorem move_complement {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hb : Disjoint A B) (hc : Disjoint A C)
    (he : B.card = C.card) :
    ∃ σ : Equiv.Perm α, A.map σ.toEmbedding = A ∧ B.map σ.toEmbedding = C := by
  let P := fun x => x ∉ A
  have hB : (B.subtype P).map (Function.Embedding.subtype P) = B :=
    subtype_map_of_mem fun _ hx => disjoint_left.mp hb.symm hx
  have hC : (C.subtype P).map (Function.Embedding.subtype P) = C :=
    subtype_map_of_mem fun _ hx => disjoint_left.mp hc.symm hx
  have he' : (B.subtype P).card = (C.subtype P).card := by
    have hb' := congrArg Finset.card hB
    have hc' := congrArg Finset.card hC
    rw [card_map] at hb' hc'
    exact hb'.trans (he.trans hc'.symm)
  obtain ⟨τ, hτ⟩ := exists_block_permutation _ _ he'
  let σ := Equiv.Perm.ofSubtype τ
  refine ⟨σ, ?_, ?_⟩
  · have ha : ∀ x ∈ A, σ x = x := fun _ hx =>
      Equiv.Perm.ofSubtype_apply_of_not_mem τ (fun hn => hn hx)
    rw [map_eq_image]
    refine Eq.trans ?_ (image_id (s := A))
    exact image_congr fun ⦃x⦄ hx => ha x hx
  · calc
      _ = ((B.subtype P).map (Function.Embedding.subtype P)).map σ.toEmbedding := by rw [hB]
      _ = ((B.subtype P).map τ.toEmbedding).map (Function.Embedding.subtype P) := by
        rw [map_map, map_map]
        rw [map_eq_image, map_eq_image]
        exact image_congr fun ⦃x⦄ _ => Equiv.Perm.ofSubtype_apply_of_mem τ x.property
      _ = C := by rw [hτ, hC]

theorem trial_disjoint_order {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) (h : Disjoint A B) (f : Finset α → Finset α → ℝ) :
    (𝔼 π : Equiv.Perm α, f (A.map π.toEmbedding) (B.map π.toEmbedding)) =
      𝔼 X ∈ powersetCard A.card (univ : Finset α),
        𝔼 Y ∈ powersetCard B.card (univ \ X), f X Y := by
  let S := powersetCard B.card (univ \ A)
  have hn : S.Nonempty := ⟨B, mem_powersetCard.mpr
    ⟨subset_sdiff.mpr ⟨subset_univ _, h.symm⟩, rfl⟩⟩
  have he (C : Finset α) (hC : C ∈ S) :
      (𝔼 π : Equiv.Perm α, f (A.map π.toEmbedding) (B.map π.toEmbedding)) =
      𝔼 π : Equiv.Perm α, f (A.map π.toEmbedding) (C.map π.toEmbedding) := by
    obtain ⟨hc, he⟩ := mem_powersetCard.mp hC
    obtain ⟨σ, ha, hb⟩ := move_complement A C B (subset_sdiff.mp hc).2.symm h he
    refine Fintype.expect_equiv (Equiv.mulRight σ) _ _ fun π => ?_
    have hm (X : Finset α) : X.map (π * σ).toEmbedding =
        (X.map σ.toEmbedding).map π.toEmbedding := by rw [map_map]; rfl
    change _ = f (A.map (π * σ).toEmbedding) (C.map (π * σ).toEmbedding)
    rw [hm, hm, ha, hb]
  rw [← trial_permutation_slice A (fun X => 𝔼 Y ∈ powersetCard B.card (univ \ X), f X Y)]
  calc
    _ = 𝔼 C ∈ S, 𝔼 π : Equiv.Perm α, f (A.map π.toEmbedding) (C.map π.toEmbedding) :=
      (expect_const hn _).symm.trans (expect_congr rfl he)
    _ = _ := by
      rw [expect_comm]
      refine expect_congr rfl fun π _ => ?_
      have hs : S.map (Finset.mapEmbedding π.toEmbedding).toEmbedding =
          powersetCard B.card (univ \ A.map π.toEmbedding) := by
        unfold S
        rw [← powersetCard_map, Finset.map_sdiff, univ_map_equiv_to_embedding]
      rw [← hs, expect_eq_sum_div_card, expect_eq_sum_div_card, card_map, sum_map]
      rfl

theorem swap_block {α : Type*} [DecidableEq α] (A : Finset α) (p q : α)
    (h : p ∈ A ↔ q ∈ A) : A.map (Equiv.swap p q).toEmbedding = A := by
  ext x
  rw [mem_map_equiv]
  simp only [Equiv.symm_swap]
  by_cases hp : x = p
  · subst x
    rw [Equiv.swap_apply_left]
    exact h.symm
  by_cases hq : x = q
  · subst x
    rw [Equiv.swap_apply_right]
    exact h
  rw [Equiv.swap_apply_of_ne_of_ne hp hq]

theorem trial_marked_order {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) (h : Disjoint A B) (p : α) (hp : p ∈ A)
    (f : Finset α → Finset α → α → ℝ) :
    (𝔼 π : Equiv.Perm α, f (A.map π.toEmbedding)
      ((insert p B).map π.toEmbedding) (π p)) =
      𝔼 X ∈ powersetCard A.card (univ : Finset α), 𝔼 x ∈ X,
        𝔼 Y ∈ powersetCard B.card (univ \ X), f X (insert x Y) x := by
  simp only [map_insert, Equiv.toEmbedding_apply]
  have he (q : α) (hq : q ∈ A) :
      (𝔼 π : Equiv.Perm α, f (A.map π.toEmbedding) (insert (π p) (B.map π.toEmbedding)) (π p)) =
      𝔼 π : Equiv.Perm α, f (A.map π.toEmbedding) (insert (π q) (B.map π.toEmbedding)) (π q) := by
    let σ := Equiv.swap p q
    have ha := swap_block A p q (iff_of_true hp hq)
    have hb := swap_block B p q (iff_of_false (disjoint_left.mp h hp) (disjoint_left.mp h hq))
    refine Fintype.expect_equiv (Equiv.mulRight σ) _ _ fun π => ?_
    have hm (X : Finset α) : X.map (π * σ).toEmbedding =
        (X.map σ.toEmbedding).map π.toEmbedding := by rw [map_map]; rfl
    change _ = f (A.map (π * σ).toEmbedding)
      (insert (π (σ q)) (B.map (π * σ).toEmbedding)) (π (σ q))
    rw [hm, hm, show σ q = p from Equiv.swap_apply_right _ _, ha, hb]
  calc
    _ = 𝔼 q ∈ A, 𝔼 π : Equiv.Perm α,
        f (A.map π.toEmbedding) (insert (π q) (B.map π.toEmbedding)) (π q) :=
      (expect_const ⟨p, hp⟩ _).symm.trans (expect_congr rfl he)
    _ = 𝔼 π : Equiv.Perm α, 𝔼 x ∈ A.map π.toEmbedding,
        f (A.map π.toEmbedding) (insert x (B.map π.toEmbedding)) x := by
      rw [expect_comm]
      refine expect_congr rfl fun π _ => ?_
      rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_map, sum_map]
      rfl
    _ = _ := by
      rw [trial_disjoint_order A B h (fun X Y => 𝔼 x ∈ X, f X (insert x Y) x)]
      exact expect_congr rfl fun X _ => expect_comm _ _ _

end Window.Pairs
