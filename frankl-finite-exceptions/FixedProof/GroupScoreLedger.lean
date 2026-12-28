module

public import FixedProof.Scores.Blocks

@[expose] public section

open Finset
open scoped BigOperators

namespace Last

variable {α : Type*} [DecidableEq α]

/-- An accepted group supplies rows whose offsets and linear scores are
additive. Scores are summed separately on the two sides so the same
ledger also records the overlap between a prefix and a suffix. -/
theorem G_rows_score {f : ℤ → Finset α → Finset α → Prop} (c : α → ℝ) (κ e : ℤ) (a : ℕ) :
    ∀ (z : ℤ) (X Y : Finset α), G f κ e a z X Y →
      (X.card : ℤ) = (a + 1) * κ + z → (Y.card : ℤ) = (a + 1) * e - z →
      ∃ (l : Fin (a + 1) → ℤ) (R S : Fin (a + 1) → Finset α),
        (∑ i, l i = z) ∧ univ.biUnion R = X ∧ univ.biUnion S = Y ∧
        (∑ i, ∑ x ∈ R i, c x) = ∑ x ∈ X, c x ∧
        (∑ i, ∑ x ∈ S i, c x) = ∑ x ∈ Y, c x ∧
        ∀ i, R i ⊆ X ∧ S i ⊆ Y ∧ f (l i) (R i) (S i) ∧
          ((R i).card : ℤ) = κ + l i ∧ ((S i).card : ℤ) = e - l i := by
  induction a with
  | zero =>
    intro z X Y hG c1 c2
    refine ⟨fun _ => z, fun _ => X, fun _ => Y, by simp, by ext; simp, by ext; simp, by simp, by simp, ?_⟩
    exact fun _ => ⟨Subset.rfl, Subset.rfl, hG, by simpa using c1, by simpa using c2⟩
  | succ a ih =>
    rintro z X Y ⟨i, l, X', Y', hz, hX, hY, d1, d2, hG, hf⟩ c1 c2
    obtain ⟨ls, R, S, hsum, uI, uO, hI, hO, hrows⟩ := ih _ _ _ hG d1 d2
    refine ⟨Fin.snoc ls l, Fin.snoc R (X \ X'), Fin.snoc S (Y \ Y'), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hsum, hz]
    · ext x
      simp only [mem_biUnion, mem_univ, true_and]
      rw [Fin.exists_fin_succ']
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have E : (∃ i, x ∈ R i) ↔ x ∈ X' := by rw [← uI]; simp
      rw [E, mem_sdiff]
      have hx := @hX x
      tauto
    · ext x
      simp only [mem_biUnion, mem_univ, true_and]
      rw [Fin.exists_fin_succ']
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have E : (∃ i, x ∈ S i) ↔ x ∈ Y' := by rw [← uO]; simp
      rw [E, mem_sdiff]
      have hx := @hY x
      tauto
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hI]
      exact (add_comm _ _).trans (sum_sdiff hX)
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hO]
      exact (add_comm _ _).trans (sum_sdiff hY)
    · intro k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simp only [Fin.snoc_last]
        have s1 := card_sdiff_add_card_eq_card hX
        have s2 := card_sdiff_add_card_eq_card hY
        refine ⟨sdiff_subset, sdiff_subset, hf, ?_, ?_⟩ <;>
          push_cast at c1 c2 ⊢ <;> zify at s1 s2 <;> linarith
      · obtain ⟨rX, sY, hf', h1, h2⟩ := hrows j
        simp only [Fin.snoc_castSucc]
        exact ⟨rX.trans hX, sY.trans hY, hf', h1, h2⟩

end Last
