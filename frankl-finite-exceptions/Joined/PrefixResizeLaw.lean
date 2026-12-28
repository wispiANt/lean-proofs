module

public import Joined.CentralPairConditionalFirst
public import Joined.CentralResidualMoments
public import Joined.ForwardChainHistory

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Shrinking a uniform prefix conditional on its present set gives
a uniform subrow of the requested size. -/
theorem order_prefix_shrink_uniform {n k l : ℕ} (hlk : l ≤ k) (hk : k ≤ n)
    (e : Equiv.Perm (Fin n)) (F : Row n → ℝ) :
    (𝔼 p ∈ univ.filter (fun p => orderedPrefix p k = orderedPrefix e k),
      F (orderedPrefix p l)) = 𝔼 Y ∈ (orderedPrefix e k).powersetCard l, F Y := by
  classical
  let X := orderedPrefix e k
  let R : Equiv.Perm (Equiv.Perm (Fin n)) :=
    { toFun := fun e => Fin.revPerm.trans e
      invFun := fun e => Fin.revPerm.trans e
      left_inv := fun e => by apply Equiv.ext; intro x; simp
      right_inv := fun e => by apply Equiv.ext; intro x; simp }
  have hEq :
      (𝔼 p ∈ univ.filter (fun p => orderedPrefix p k = X), F (orderedPrefix p l)) =
      𝔼 p ∈ univ.filter (fun p => orderedPrefix p (n-k) = orderedPrefix (R e) (n-k)),
        F ((orderedPrefix p (n-l))ᶜ) := by
    refine expect_equiv R ?_ ?_
    · intro p
      simp only [mem_filter,mem_univ,true_and]
      change orderedPrefix p k = orderedPrefix e k ↔ orderedPrefix (R p) (n-k) = orderedPrefix (R e) (n-k)
      simp only [R,Equiv.coe_fn_mk,ordered_prefix_reverse_complement hk,compl_inj_iff]
    · intro p _
      simp only [R,Equiv.coe_fn_mk,ordered_prefix_reverse_complement (hlk.trans hk),compl_compl]
  rw [hEq,order_prefix_set_terminal_uniform (by omega : n-k ≤ n-l) (Nat.sub_le _ _)
    (R e) (fun A => F Aᶜ)]
  have hHead : orderedPrefix (R e) (n-k) = Xᶜ := ordered_prefix_reverse_complement hk e
  rw [hHead]
  let E : Equiv.Perm (Row n) := ⟨(·ᶜ),(·ᶜ),compl_compl,compl_compl⟩
  refine expect_equiv E ?_ (fun _ _ => rfl)
  intro A
  change A ∈ (slice n (n-l)).filter (Xᶜ ⊆ ·) ↔ Aᶜ ∈ X.powersetCard l
  have hc : Xᶜ ⊆ A ↔ Aᶜ ⊆ X := by
    constructor
    · intro h x hx
      by_contra hn
      exact mem_compl.mp hx (h (mem_compl.mpr hn))
    · intro h x hx
      by_contra hn
      exact mem_compl.mp hx (h (mem_compl.mpr hn))
  simp only [mem_filter,mem_powersetCard,slice,subset_univ,true_and,card_compl,Fintype.card_fin,hc]
  have hCard : A.card ≤ n := by simpa using A.card_le_univ
  have hEq' : A.card = n-l ↔ n-A.card = l := by omega
  rw [hEq',and_comm]

/-- This conditional prefix law covers both directions of resize. -/
theorem order_prefix_resize_uniform {n k l : ℕ} (hk : k ≤ n) (hl : l ≤ n)
    (X : Row n) (hX : X.card = k) (F : Row n → ℝ) :
    (𝔼 p ∈ univ.filter (fun p => orderedPrefix p k = X), F (orderedPrefix p l)) =
      if k ≤ l then 𝔼 A ∈ (slice n l).filter (X ⊆ ·), F A
      else 𝔼 A ∈ X.powersetCard l, F A := by
  obtain ⟨e,he⟩ := uniform_prefix_exists hk X (mem_powersetCard.mpr ⟨subset_univ _,hX⟩)
  subst X
  by_cases h : k ≤ l
  · rw [if_pos h]
    exact order_prefix_set_terminal_uniform h hl e F
  · rw [if_neg h]
    exact order_prefix_shrink_uniform (by omega) hk e F

end WindowRanks
