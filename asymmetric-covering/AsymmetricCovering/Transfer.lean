module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card

/-! The loss in passing from frozen labels to outgoing moves (Ye, Lemma 13). -/
public section
namespace AsymmetricCovering
open Finset

variable {X B I Y A : Type} [DecidableEq B] [DecidableEq Y]

/-- No symmetry assumption on the allowed destinations. -/
theorem directed_transfer (allowed : Finset X) (permitted : Finset I)
    (block : I → B) (Q : I → Finset B) (t : B → A) (dest : I → B → A)
    (label : I → (B → A) → Y) (actual : X → Y)
    (realize : ∀ i ∈ permitted, ∃ x ∈ allowed, actual x = label i (dest i))
    (localChange : ∀ i ∈ permitted, ∀ b, b ≠ block i → dest i b = t b)
    (query : ∀ i u u', (∀ b ∈ Q i, u b = u' b) → label i u = label i u') :
    (permitted.image (fun i => label i t)).card ≤
      (allowed.image actual).card + (permitted.filter fun i => block i ∈ Q i).card := by
  let bad := permitted.filter fun i => block i ∈ Q i
  let f := fun i => label i t
  have hs : permitted.image f ⊆ allowed.image actual ∪ bad.image f := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    by_cases hb : block i ∈ Q i
    · exact mem_union_right _ (mem_image_of_mem f (mem_filter.mpr ⟨hi,hb⟩))
    obtain ⟨x,hx,he⟩ := realize i hi
    refine mem_union_left _ (mem_image.mpr ⟨x,hx,he.trans (query i _ _ ?_)⟩)
    intro b h
    exact localChange i hi b (fun e => hb (e ▸ h))
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))

/-- Use all block/short-action pairs and a bijection for each action.
This counts over uniform shifts without conditioning on permitted moves. -/
theorem shift_count [Fintype B] [Fintype I] [Fintype X]
    (shift : B → I → X ≃ X) (Q : X → Finset B) :
    (∑ x : X, ∑ b : B, ∑ i : I, if b ∈ Q (shift b i x) then 1 else 0 : ℕ) =
      Fintype.card I * ∑ y : X, (Q y).card := by
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext b
    rw [sum_comm]
    arg 2
    ext i
    rw [Equiv.sum_comp (shift b i) (fun y => if b ∈ Q y then (1 : ℕ) else 0)]
  simp only [sum_const, card_univ, smul_eq_mul, ← mul_sum]
  rw [sum_comm]
  simp

end AsymmetricCovering
