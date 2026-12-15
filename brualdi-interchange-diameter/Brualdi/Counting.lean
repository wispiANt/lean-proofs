module

public import Brualdi.Margins

@[expose] public section

namespace BipartiteFeedback

variable {r c : ℕ}

/-- The cells where the two boards differ. -/
def differences (A B : Board r c) : Finset (Fin r × Fin c) :=
  Finset.univ.filter fun z => A z.1 z.2 ≠ B z.1 z.2

theorem differences_card (A B : Board r c) :
    (differences A B).card = ∑ x, ((plus A B x).card + (plus B A x).card) := by
  simp only [differences, plus, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases A i x <;> cases B i x <;> decide

private theorem cycleCells_card (k : ℕ) (a : ℕ → Fin r) (b : ℕ → Fin c)
    (hb : Set.InjOn b (Set.Iio k)) (ha : ∀ t < k, a t ≠ a (t+1)) :
    (cycleCells k a b).card = 2*k := by
  unfold cycleCells
  rw [Finset.card_biUnion]
  · calc
      _ = ∑ _t ∈ Finset.range k, 2 := by
        apply Finset.sum_congr rfl
        intro t ht
        exact Finset.card_pair_eq_two_iff.mpr fun he =>
          ha t (Finset.mem_range.mp ht) (congrArg Prod.fst he)
      _ = 2*k := by simp [Nat.mul_comm]
  · intro s hs t ht hst
    apply Finset.disjoint_left.mpr
    intro z hz hw
    have hne : b s ≠ b t :=
      fun he => hst (hb (Finset.mem_range.mp hs) (Finset.mem_range.mp ht) he)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz hw
    rcases hz with rfl | rfl <;> rcases hw with hw | hw <;>
      exact hne (congrArg Prod.snd hw)

private theorem differences_flip (A B : Board r c) (S : Finset (Fin r × Fin c))
    (h : S ⊆ differences A B) :
    (differences (flipCells A S) B).card + S.card = (differences A B).card := by
  have he : differences (flipCells A S) B = differences A B \ S := by
    ext ⟨i,x⟩
    by_cases hs : (i,x) ∈ S
    · have hne : A i x ≠ B i x := (Finset.mem_filter.mp (h hs)).2
      have heq : (!A i x) = B i x := by
        revert hne
        cases A i x <;> cases B i x <;> decide
      simp [differences, flipCells, hs, heq]
    · simp [differences, flipCells, hs]
  rw [he]
  exact Finset.card_sdiff_add_card_eq_card h

/-- Flipping an alternating cycle corrects two distinct cells per column. -/
theorem cycle_drop (A B : Board r c) (k : ℕ) (a : ℕ → Fin r) (b : ℕ → Fin c)
    (hb : Set.InjOn b (Set.Iio k))
    (h : ∀ t < k, a t ∈ plus A B (b t) ∧ a (t+1) ∈ plus B A (b t)) :
    (differences (flipCells A (cycleCells k a b)) B).card + 2*k =
      (differences A B).card := by
  simp only [plus, Finset.mem_filter, Finset.mem_univ, true_and] at h
  have ha : ∀ t < k, a t ≠ a (t+1) := by
    intro t ht he
    have ht' := (h t ht).1.1
    rw [he, (h t ht).2.2] at ht'
    contradiction
  rw [← cycleCells_card k a b hb ha]
  apply differences_flip
  intro z hz
  obtain ⟨t, ht, hmem⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h t (Finset.mem_range.mp ht)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl <;> simp [differences, h₁, h₂, h₃, h₄]

end BipartiteFeedback
