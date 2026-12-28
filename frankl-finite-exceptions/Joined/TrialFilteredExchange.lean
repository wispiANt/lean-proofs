module

public import Joined.TrialOrderPreserves

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

private theorem filtered_preserves {α : Type*} [DecidableEq α] (A : Finset α)
    {p q : α} (hp : p ∈ A) (hq : q ∈ A) (x : α) :
    Equiv.swap p q x ∈ A ↔ x ∈ A := by
  by_cases hxp : x = p
  · subst x
    simpa using iff_of_true hq hp
  by_cases hxq : x = q
  · subst x
    simpa using iff_of_true hp hq
  rw [Equiv.swap_apply_of_ne_of_ne hxp hxq]

private theorem filtered_map {α : Type*} [DecidableEq α] (A : Finset α)
    {p q : α} (hp : p ∈ A) (hq : q ∈ A) (π : Equiv.Perm α) :
    A.map (π * Equiv.swap p q).toEmbedding = A.map π.toEmbedding := by
  ext x
  let y := π.symm x
  have hy : π y = x := π.apply_symm_apply x
  rw [← hy, mem_map, mem_map]
  constructor
  · rintro ⟨u, hu, hu'⟩
    have h : Equiv.swap p q u = y := by
      apply π.injective
      exact hu'
    exact ⟨y, h ▸ (filtered_preserves A hp hq u).2 hu, rfl⟩
  · rintro ⟨u, hu, hu'⟩
    have h : u = y := π.injective hu'
    subst u
    refine ⟨Equiv.swap p q y, (filtered_preserves A hp hq y).2 hu, ?_⟩
    change π (Equiv.swap p q (Equiv.swap p q y)) = π y
    simp

private theorem filtered_expect {α β : Type*} (e : α ↪ β)
    (s : Finset α) (f : β → ℝ) :
    (𝔼 a ∈ s.map e, f a) = 𝔼 a ∈ s, f (e a) := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_map, sum_map]

theorem trial_filtered_exchange {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (s t : ℤ) (p : TrialOrders α β)
    (A : Finset α) (B : Finset β) (ha : A ⊆ trialFront α s) (hb : B ⊆ trialFront β t)
    (x : α) (y : β) (hx : x ∈ A) (hy : y ∈ B)
    (F : Finset α → Finset β → α → β → ℝ) :
    (𝔼 o ∈ trialOrdersAt α β s t, F (A.map (p*o).1.toEmbedding)
      (B.map (p*o).2.toEmbedding) ((p*o).1 x) ((p*o).2 y)) =
    (𝔼 o ∈ trialOrdersAt α β s t,
      let X := A.map (p*o).1.toEmbedding
      let Y := B.map (p*o).2.toEmbedding
      𝔼 a ∈ X, 𝔼 b ∈ Y, F X Y a b) := by
  let f (u : α) (v : β) (o : TrialOrders α β) :=
    F (A.map (p*o).1.toEmbedding) (B.map (p*o).2.toEmbedding) ((p*o).1 u) ((p*o).2 v)
  let O := trialOrdersAt α β s t
  have he (u : α) (hu : u ∈ A) (v : β) (hv : v ∈ B) :
      (𝔼 o ∈ O, f x y o) = 𝔼 o ∈ O, f u v o := by
    let σ : TrialOrders α β := (Equiv.swap x u,Equiv.swap y v)
    have hm (o : TrialOrders α β) (ho : o ∈ O) : o*σ ∈ O := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      change (trialFront α s).map (o.1 * Equiv.swap x u).toEmbedding = _ ∧
        (trialFront β t).map (o.2 * Equiv.swap y v).toEmbedding = _
      rw [filtered_map _ (ha hx) (ha hu),filtered_map _ (hb hy) (hb hv)]
      exact (mem_filter.mp ho).2
    have inv (o : TrialOrders α β) (_ : o ∈ O) : o*σ*σ = o := by
      rw [mul_assoc,show σ*σ = 1 by ext <;> simp [σ],mul_one]
    refine expect_bij' (fun o _ => o*σ) (fun o _ => o*σ) hm hm inv inv ?_
    intro o _
    unfold f
    rw [← mul_assoc]
    change _ = F (A.map ((p*o).1 * Equiv.swap x u).toEmbedding)
      (B.map ((p*o).2 * Equiv.swap y v).toEmbedding)
      ((p*o).1 (Equiv.swap x u u)) ((p*o).2 (Equiv.swap y v v))
    rw [filtered_map _ hx hu,filtered_map _ hy hv,Equiv.swap_apply_right,Equiv.swap_apply_right]
  calc
    _ = 𝔼 u ∈ A, 𝔼 v ∈ B, 𝔼 o ∈ O, f u v o := by
      refine (expect_const ⟨x,hx⟩ _).symm.trans (expect_congr rfl fun u hu => ?_)
      exact (expect_const ⟨y,hy⟩ _).symm.trans (expect_congr rfl (he u hu))
    _ = 𝔼 u ∈ A, 𝔼 o ∈ O, 𝔼 v ∈ B, f u v o :=
      expect_congr rfl fun _ _ => expect_comm _ _ _
    _ = _ := by
      rw [expect_comm]
      simp only [filtered_expect,Equiv.toEmbedding_apply]
      rfl

end Window.Pairs
