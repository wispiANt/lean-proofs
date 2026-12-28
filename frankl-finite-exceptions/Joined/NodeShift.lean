module

public import Joined.FreeOrderData
public import Joined.ResidualShift

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def nodeResidual {n : ℕ} (I : Row n) (c : Fin n → ℝ) (K b : ℕ) (h₀ : ℝ) (X : Row n) : ℝ :=
  (∑ i ∈ X, c i) - (X ∩ I).card + b*(K+h₀)

def NodeScore {n : ℕ} (I : Row n) (c : Fin n → ℝ) : Prop :=
  (∀ x ∈ I, ∀ y ∉ I, x < y) ∧
  (∀ x y, x < y → (x ∈ I ↔ y ∈ I) → c x ≤ c y) ∧
  (∀ x ∈ I, ∀ y ∉ I, c x - c y ≤ 1)

theorem node_shift {n : ℕ} (I : Row n) (c : Fin n → ℝ) (K b : ℕ) (h₀ : ℝ)
    (hc : NodeScore I c) (X : Row n) (x y : Fin n) (hx : x ∈ X) (hy : y ∉ X) (hxy : x < y) :
    (rightShift X x y).card = X.card ∧ (rightShift X x y ∩ I).card ≤ (X ∩ I).card ∧
    nodeResidual I c K b h₀ X ≤ nodeResidual I c K b h₀ (rightShift X x y) := by
  have hi : y ∈ I → x ∈ I := by
    intro h
    by_contra h'
    exact (lt_asymm hxy (hc.1 y h x h'))
  refine ⟨?_,?_,?_⟩
  · rw [rightShift,card_insert_of_notMem (fun h => hy (mem_of_mem_erase h)),
      card_erase_of_mem hx,Nat.sub_add_cancel (card_pos.mpr ⟨x,hx⟩)]
  · by_cases h : y ∈ I
    · have he : rightShift X x y ∩ I = insert y ((X ∩ I).erase x) := by
        ext i
        by_cases e : i = y <;> simp [rightShift,e,h,and_assoc,and_left_comm]
      rw [he,card_insert_of_notMem (by simp [hy]),card_erase_of_mem (mem_inter.mpr ⟨hx,hi h⟩)]
      exact le_of_eq (Nat.sub_add_cancel (card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,hi h⟩⟩))
    · apply card_le_card
      intro i hi'
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hi'
      rcases mem_insert.mp h₁ with e | e
      · exact (h (e ▸ h₂)).elim
      exact mem_inter.mpr ⟨mem_of_mem_erase e,h₂⟩
  · exact add_le_add (artificial_residual_right_shift I X c x y hx hy hi
      (hc.2.1 x y hxy) (fun a b => hc.2.2 x a y b)) le_rfl

end Window.Pairs
