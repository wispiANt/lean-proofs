module

public import Joined.TrialJointOrder

@[expose] public section

open Finset
open scoped BigOperators

namespace Window.Pairs

/-- Randomize the added label by varying its position before the
permutation. A hit on the partner and a miss have fixed representatives. -/
theorem trial_private_order_add {α : Type*} [Fintype α] [DecidableEq α]
    (A C : Finset α) (h : Disjoint A C) (p q : α) (hp : p ∈ A) (hq : q ∉ A ∪ C)
    (F : Finset α → Finset α → α → ℝ) :
    let partner := insert q C
    let old := A.erase p
    let E (t : α) := 𝔼 π : Equiv.Perm α,
      F (A.map π.toEmbedding) ((insert t C).map π.toEmbedding) (π p)
    (𝔼 π : Equiv.Perm α, 𝔼 x ∈ univ \ old.map π.toEmbedding,
      F (insert x (old.map π.toEmbedding)) (partner.map π.toEmbedding) x) =
      𝔼 x ∈ univ \ old, if x ∈ partner then E p else E q := by
  intro partner old E
  have hq' : q ∉ A ∧ q ∉ C := by simpa only [mem_union, not_or] using hq
  have hd : Disjoint A partner := disjoint_insert_right.mpr ⟨hq'.1,h⟩
  have hp' : p ∉ partner := disjoint_left.mp hd hp
  have ho : p ∉ old := notMem_erase _ _
  let G (x : α) := 𝔼 π : Equiv.Perm α,
    F (insert (π x) (old.map π.toEmbedding)) (partner.map π.toEmbedding) (π x)
  have he (x y : α) (hx : x ∉ old) (hy : y ∉ old) (heq : x ∈ partner ↔ y ∈ partner) :
      G x = G y := by
    let σ := Equiv.swap x y
    have h₁ := swap_block old x y (iff_of_false hx hy)
    have h₂ := swap_block partner x y heq
    refine Fintype.expect_equiv (Equiv.mulRight σ) _ _ fun π => ?_
    have hm (X : Finset α) : X.map (π * σ).toEmbedding =
        (X.map σ.toEmbedding).map π.toEmbedding := by rw [map_map]; rfl
    change _ = F (insert (π (σ y)) (old.map (π * σ).toEmbedding))
      (partner.map (π * σ).toEmbedding) (π (σ y))
    rw [hm, hm, show σ y = x from Equiv.swap_apply_right _ _, h₁, h₂]
  have hmiss : G p = E q := by
    have ha : insert p old = A := insert_erase hp
    refine expect_congr rfl fun π _ => ?_
    have hm := congrArg (fun s : Finset α => s.map π.toEmbedding) ha
    simp only [map_insert, Equiv.toEmbedding_apply] at hm
    rw [hm]
  have hhit : G q = E p := by
    let σ := Equiv.swap q p
    have h₁ := swap_block old q p (iff_of_false (fun hx => hq'.1 (mem_of_mem_erase hx)) ho)
    have h₂ := swap_block C q p (iff_of_false hq'.2 (disjoint_left.mp h hp))
    refine Fintype.expect_equiv (Equiv.mulRight σ) _ _ fun π => ?_
    have hm (X : Finset α) : X.map (π * σ).toEmbedding =
        (X.map σ.toEmbedding).map π.toEmbedding := by rw [map_map]; rfl
    change _ = F (A.map (π * σ).toEmbedding)
      ((insert p C).map (π * σ).toEmbedding) (π (σ p))
    have ha : A.map σ.toEmbedding = insert q old := by
      calc
        _ = (insert p old).map σ.toEmbedding := by rw [show insert p old = A from insert_erase hp]
        _ = _ := by rw [map_insert, Equiv.toEmbedding_apply, h₁, Equiv.swap_apply_right]
    rw [hm, hm, ha]
    simp only [partner, map_insert, Equiv.toEmbedding_apply, h₂, σ, Equiv.swap_apply_right]
  calc
    _ = 𝔼 x ∈ univ \ old, G x := by
      unfold G
      rw [expect_comm (univ \ old)]
      refine expect_congr rfl fun π _ => ?_
      have hm : (univ \ old).map π.toEmbedding = univ \ old.map π.toEmbedding := by
        rw [Finset.map_sdiff, univ_map_equiv_to_embedding]
      rw [← hm, expect_eq_sum_div_card, expect_eq_sum_div_card, card_map, sum_map]
      rfl
    _ = _ := by
      refine expect_congr rfl fun x hx => ?_
      have hn := (mem_sdiff.mp hx).2
      split
      · next hy => exact (he x q hn (fun hz => hq'.1 (mem_of_mem_erase hz))
          (iff_of_true hy (mem_insert_self _ _))).trans hhit
      · next hy => exact (he x p hn ho (iff_of_false hy hp')).trans hmiss

end Window.Pairs
