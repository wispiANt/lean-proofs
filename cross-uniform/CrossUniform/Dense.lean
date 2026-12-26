module

public import CrossUniform.Basic

@[expose] public section

namespace CrossUniform
open Finset
variable {n k t : ℕ}

theorem inside (F G : Finset (Fin n)) : F.card + G.card ≤ n + (F ∩ G).card := by
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add_right (by simpa using card_le_card (subset_univ (F ∪ G))) _

theorem dense_C (ht : t ≤ k) (hk : k ≤ n) (hd : n+t ≤ 2*k) :
    C n k t = (layer n k).card := by
  apply le_antisymm (C_le fun _ _ _ _ => card_le_card model_sub)
  let j := (n-t)/2
  obtain ⟨S,hS⟩ := layer_nonempty (show t+2*j ≤ n by unfold j; omega)
  have hs := mem_layer.mp hS
  apply le_trans _ (model_le_C (k := k) (show j ≤ k-t by unfold j; omega) hs)
  apply card_le_card
  intro F hf
  refine mem_filter.mpr ⟨hf, ?_⟩
  have := inside F S
  have := mem_layer.mp hf
  unfold j at *
  omega

theorem dense (ht : t ≤ k) (hk : k ≤ n) (hd : n+t ≤ 2*k) (A B : Family n) :
    (admissible k t A B → A.card * B.card ≤ C n k t ^ 2) ∧
    ((admissible k t A B ∧ A.card * B.card = C n k t ^ 2) ↔ extremal k t A B) := by
  rw [dense_C ht hk hd, Nat.pow_two, extremal, ite_eq_left hd]
  refine ⟨fun h => Nat.mul_le_mul (card_le_card h.1) (card_le_card h.2.1), ?_⟩
  have hp := card_pos.mpr (layer_nonempty hk)
  constructor
  · rintro ⟨⟨ha,hb,_⟩,he⟩
    constructor
    · apply eq_of_subset_of_card_le ha
      by_contra! hl
      exact (Nat.mul_le_mul_left _ (card_le_card hb) |>.trans_lt
        (Nat.mul_lt_mul_of_pos_right hl hp)).ne he
    · apply eq_of_subset_of_card_le hb
      by_contra! hl
      exact (Nat.mul_le_mul_right _ (card_le_card ha) |>.trans_lt
        (Nat.mul_lt_mul_of_pos_left hl hp)).ne he
  · rintro ⟨rfl,rfl⟩
    refine ⟨⟨Subset.rfl, Subset.rfl, ?_⟩,rfl⟩
    intro F hf G hg
    have := inside F G
    rw [mem_layer] at hf hg
    omega

end CrossUniform
