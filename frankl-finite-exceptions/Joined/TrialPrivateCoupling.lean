module

public import Joined.TrialOwnedOrder
public import Joined.TrialPrivateOrder

@[expose] public section

open Finset
open scoped BigOperators

namespace Window.Pairs

/-- Transfer estimates on the two fixed order experiments to an
independent uniform addition and deletion from the first row. -/
theorem trial_private_order_step {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (h : Disjoint A C) (h' : Disjoint B D)
    (p q : α) (hp : p ∈ A) (hq : q ∉ A ∪ C) (r : β) (hr : r ∉ B ∪ D)
    (F : Finset α → Finset α → Finset β → Finset β → α → β → ℝ)
    (target ε : ℝ)
    (hbound : ∀ t ∈ ({p,q} : Finset α),
      |(𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β,
        F (A.map π.toEmbedding) ((insert t C).map π.toEmbedding)
          (B.map τ.toEmbedding) (D.map τ.toEmbedding) (π p) (τ r)) - target| ≤ ε) :
    let old := A.erase p
    let prior := insert r B
    |(𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β,
      𝔼 x ∈ univ \ old.map π.toEmbedding, 𝔼 y ∈ prior.map τ.toEmbedding,
        F (insert x (old.map π.toEmbedding)) ((insert q C).map π.toEmbedding)
          ((prior.map τ.toEmbedding).erase y) (D.map τ.toEmbedding) x y) - target| ≤ ε := by
  intro old prior
  have hr' : r ∉ B ∧ r ∉ D := by simpa only [mem_union, not_or] using hr
  have hd : Disjoint prior D := disjoint_insert_left.mpr ⟨hr'.2,h'⟩
  let G (X Y : Finset α) (x : α) := 𝔼 τ : Equiv.Perm β,
    F X Y (B.map τ.toEmbedding) (D.map τ.toEmbedding) x (τ r)
  have he (X Y : Finset α) (x : α) :
      (𝔼 τ : Equiv.Perm β, 𝔼 y ∈ prior.map τ.toEmbedding,
        F X Y ((prior.map τ.toEmbedding).erase y) (D.map τ.toEmbedding) x y) = G X Y x := by
    rw [← trial_owned_order_label prior D hd r (mem_insert_self _ _)
      (fun U V y => F X Y (U.erase y) V x y)]
    refine expect_congr rfl fun τ _ => ?_
    have hn : τ r ∉ B.map τ.toEmbedding := by simpa using hr'.1
    simp only [prior, map_insert, Equiv.toEmbedding_apply, erase_insert hn]
  let E (t : α) := 𝔼 π : Equiv.Perm α,
    G (A.map π.toEmbedding) ((insert t C).map π.toEmbedding) (π p)
  have hn : (univ \ old).Nonempty := ⟨p,mem_sdiff.mpr ⟨mem_univ _,notMem_erase _ _⟩⟩
  have heq : (𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β,
      𝔼 x ∈ univ \ old.map π.toEmbedding, 𝔼 y ∈ prior.map τ.toEmbedding,
        F (insert x (old.map π.toEmbedding)) ((insert q C).map π.toEmbedding)
          ((prior.map τ.toEmbedding).erase y) (D.map τ.toEmbedding) x y) =
      𝔼 x ∈ univ \ old, if x ∈ insert q C then E p else E q := by
    refine Eq.trans ?_ (trial_private_order_add A C h p q hp hq G)
    refine expect_congr rfl fun π _ => ?_
    rw [expect_comm (univ : Finset (Equiv.Perm β)) (univ \ old.map π.toEmbedding)]
    exact expect_congr rfl fun x _ => he _ _ x
  rw [heq]
  have heq' : (𝔼 x ∈ univ \ old, if x ∈ insert q C then E p else E q) - target =
      𝔼 x ∈ univ \ old, ((if x ∈ insert q C then E p else E q) - target) := by
    rw [expect_sub_distrib, expect_const hn]
  rw [heq']
  refine (abs_expect_le _ _).trans (expect_le hn fun x _ => ?_)
  split
  · exact hbound p (by simp)
  · exact hbound q (by simp)

end Window.Pairs
