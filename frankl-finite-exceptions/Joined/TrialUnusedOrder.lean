module

public import Joined.TrialUniformOrder
public import Joined.TrialUnusedScore

@[expose] public section

open Finset
open scoped BigOperators

namespace Window.Pairs

private theorem outside_swap_fixed {α : Type*} [DecidableEq α]
    (A : Finset α) (p q : α) (hp : p ∉ A) (hq : q ∉ A) (π : Equiv.Perm α) :
    A.map (π * Equiv.swap p q).toEmbedding = A.map π.toEmbedding := by
  ext x
  simp only [mem_map, Equiv.toEmbedding_apply, Equiv.Perm.mul_apply]
  have hs (y : α) (hy : y ∈ A) : Equiv.swap p q y = y := by
    have hp' : y ≠ p := fun e => hp (e ▸ hy)
    have hq' : y ≠ q := fun e => hq (e ▸ hy)
    exact Equiv.swap_apply_of_ne_of_ne hp' hq'
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, by simpa only [hs y hy] using h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, by simpa only [hs y hy] using h⟩

/-- Given the two permuted rows, a fixed position outside their union
is uniform on the unused population. The identity remains valid when
the first two rows share their boundary position. -/
theorem trial_unused_order_label {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) (p : α) (hp : p ∉ A ∪ B)
    (f : Finset α → Finset α → α → ℝ) :
    (𝔼 π : Equiv.Perm α, f (A.map π.toEmbedding) (B.map π.toEmbedding) (π p)) =
      𝔼 π : Equiv.Perm α, 𝔼 q ∈ univ \ (A.map π.toEmbedding ∪ B.map π.toEmbedding),
        f (A.map π.toEmbedding) (B.map π.toEmbedding) q := by
  let C := (univ : Finset α) \ (A ∪ B)
  have hpC : p ∈ C := mem_sdiff.mpr ⟨mem_univ _, hp⟩
  have hswap (q : α) (hq : q ∈ C) :
      (𝔼 π : Equiv.Perm α, f (A.map π.toEmbedding) (B.map π.toEmbedding) (π p)) =
        𝔼 π : Equiv.Perm α, f (A.map π.toEmbedding) (B.map π.toEmbedding) (π q) := by
    have hp' : p ∉ A ∧ p ∉ B := by simpa only [mem_union, not_or] using hp
    have hq' : q ∉ A ∧ q ∉ B := by simpa only [mem_union, not_or] using (mem_sdiff.mp hq).2
    refine Fintype.expect_equiv (Equiv.mulRight (Equiv.swap p q)) _ _ fun π => ?_
    change f (A.map π.toEmbedding) (B.map π.toEmbedding) (π p) =
      f (A.map (π * Equiv.swap p q).toEmbedding) (B.map (π * Equiv.swap p q).toEmbedding)
        (π (Equiv.swap p q q))
    rw [outside_swap_fixed A p q hp'.1 hq'.1 π, outside_swap_fixed B p q hp'.2 hq'.2 π,
      Equiv.swap_apply_right]
  calc
    _ = 𝔼 q ∈ C, 𝔼 π : Equiv.Perm α, f (A.map π.toEmbedding) (B.map π.toEmbedding) (π p) :=
      (expect_const ⟨p, hpC⟩ _).symm
    _ = 𝔼 q ∈ C, 𝔼 π : Equiv.Perm α, f (A.map π.toEmbedding) (B.map π.toEmbedding) (π q) :=
      expect_congr rfl hswap
    _ = 𝔼 π : Equiv.Perm α, 𝔼 q ∈ C, f (A.map π.toEmbedding) (B.map π.toEmbedding) (π q) :=
      expect_comm _ _ _
    _ = _ := by
      apply expect_congr rfl
      intro π _
      have hC : C.map π.toEmbedding = univ \ (A.map π.toEmbedding ∪ B.map π.toEmbedding) := by
        simp only [C, Finset.map_sdiff, Finset.map_union, univ_map_equiv_to_embedding]
      rw [← hC, expect_eq_sum_div_card, expect_eq_sum_div_card, card_map, sum_map]
      rfl

/-- Exact second moment of the conditional score of an unused
position of the outside order, where the two relevant rows can share
labels or be disjoint. Only the union size enters. -/
theorem trial_unused_order_mean_square {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) (hroom : (A ∪ B).card < Fintype.card α)
    (c : α → ℝ) (hc : ∑ x : α, c x = 0) :
    let m := Fintype.card α
    let k := (A ∪ B).card
    (𝔼 π : Equiv.Perm α,
      (𝔼 q ∈ univ \ (A.map π.toEmbedding ∪ B.map π.toEmbedding), c q) ^ 2) =
      ((k : ℝ) * (m - k) / (m * (m - 1))) * (∑ x : α, c x ^ 2) / ((m : ℝ) - k) ^ 2 := by
  intro m k
  simp only [← Finset.map_union]
  rw [trial_permutation_slice (A ∪ B) (fun X => (𝔼 q ∈ univ \ X, c q) ^ 2)]
  simpa only [LastTools.smean, m, k, card_univ] using trial_unused_mean_square (univ : Finset α) k
    (by simpa only [card_univ] using hroom) c hc

end Window.Pairs
