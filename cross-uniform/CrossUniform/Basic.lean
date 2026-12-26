module

public import CrossUniform.Statement

@[expose] public section

open Finset
namespace CrossUniform

variable {n k t j : ℕ} {S F G : Finset (Fin n)}

@[simp] theorem mem_layer : F ∈ layer n k ↔ F.card = k :=
  mem_powersetCard_univ

@[simp] theorem card_layer : (layer n k).card = n.choose k := by
  simp [layer, card_powersetCard]

theorem layer_nonempty (hk : k ≤ n) : (layer n k).Nonempty := by
  obtain ⟨F, _, hF⟩ := exists_subset_card_eq
    (show k ≤ (univ : Finset (Fin n)).card by simpa)
  exact ⟨F, mem_layer.mpr hF⟩

theorem model_sub : model k t j S ⊆ layer n k := filter_subset _ _

theorem model_admissible (hS : S.card = t + 2*j) :
    admissible k t (model k t j S) (model k t j S) := by
  refine ⟨model_sub, model_sub, ?_⟩
  intro X hx Y hy
  have h₁ := (mem_filter.mp hx).2
  have h₂ := (mem_filter.mp hy).2
  have hu := card_le_card (show (X ∩ S) ∪ (Y ∩ S) ⊆ S from
    union_subset inter_subset_right inter_subset_right)
  have hi := card_le_card (show (X ∩ S) ∩ (Y ∩ S) ⊆ X ∩ Y from
    inter_subset_inter inter_subset_left inter_subset_left)
  have := card_union_add_card_inter (X ∩ S) (Y ∩ S)
  omega

theorem model_le_C (hj : j ≤ k-t) (hS : S.card = t + 2*j) :
    (model k t j S).card ≤ C n k t := by
  unfold C
  exact le_sup_of_le (mem_range.mpr (Nat.lt_succ_of_le hj))
    (le_sup (f := fun S : Finset (Fin n) => (model k t j S).card) (mem_layer.mpr hS))

theorem C_le {b : ℕ} (h : ∀ j ≤ k-t, ∀ S : Finset (Fin n),
    S.card = t + 2*j → (model k t j S).card ≤ b) : C n k t ≤ b := by
  refine Finset.sup_le_iff.mpr fun j hj => Finset.sup_le_iff.mpr fun S hS => ?_
  exact h j (Nat.le_of_lt_succ (mem_range.mp hj)) S (mem_layer.mp hS)

theorem C_pos (ht : t ≤ k) (hk : k ≤ n) : 0 < C n k t := by
  obtain ⟨F,hF⟩ := layer_nonempty hk
  obtain ⟨S,hs,he⟩ := exists_subset_card_eq (ht.trans (mem_layer.mp hF).ge)
  apply lt_of_lt_of_le _ (model_le_C (j := 0) (Nat.zero_le _) (by simpa using he : S.card = t+2*0))
  exact card_pos.mpr ⟨F, mem_filter.mpr ⟨hF, by simp [inter_eq_right.mpr hs, he]⟩⟩

theorem attainment (ht : t ≤ k) (hk : k ≤ n) :
    ∃ A B : Family n, admissible k t A B ∧ A.card * B.card = C n k t ^ 2 := by
  have hp := C_pos ht hk
  unfold C at hp ⊢
  obtain ⟨j,_,hj⟩ := exists_mem_eq_sup (range (k-t+1)) (by simp)
    (fun j => (layer n (t+2*j)).sup fun S => (model k t j S).card)
  rw [hj] at hp ⊢
  have hn : (layer n (t+2*j)).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, sup_empty] at hp
    exact (lt_irrefl 0) hp
  obtain ⟨S,hS,hs⟩ := exists_mem_eq_sup _ hn (fun S => (model k t j S).card)
  exact ⟨_, _, model_admissible (mem_layer.mp hS), by rw [hs, Nat.pow_two]⟩

end CrossUniform
