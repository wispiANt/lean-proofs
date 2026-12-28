module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic
public import Joined.Window.Basic

@[expose] public section

namespace Window.Location

open Finset

/-- The full-cell crossings in §19.5 are bounded by the number of omitted
labels before the target threshold. Both prefixes start at the first label. -/
theorem embedding_prefix_crossings {l M k q : ℕ} (R : Fin l ↪o Fin M)
    (hkl : k ≤ l) (hkq : k ≤ q) (hqM : q ≤ M) :
    ((initialSegment l k).filter fun i => q ≤ (R i).val).card ≤
      ((initialSegment M q) \ ((univ : Finset (Fin l)).map R.toEmbedding)).card := by
  classical
  let A := (univ : Finset (Fin l)).filter fun i => (R i).val < q
  let B := initialSegment l k
  let C := initialSegment M q
  let D := (univ : Finset (Fin l)).map R.toEmbedding
  have hBA : B.filter (fun i => q ≤ (R i).val) = B \ A := by
    ext i
    simp [A, not_lt]
  have hCD : A.map R.toEmbedding = C ∩ D := by
    ext j
    simp only [A, mem_map, mem_filter, mem_univ, true_and, mem_inter, C, D, mem_initialSegment]
    exact ⟨fun ⟨i, hi, he⟩ => ⟨he ▸ hi, i, he⟩,
      fun ⟨hj, i, he⟩ => ⟨i, he.symm ▸ hj, he⟩⟩
  have hAB : A ⊆ B ∨ B ⊆ A := by
    by_cases h : B ⊆ A
    · exact Or.inr h
    · obtain ⟨i, hiB, hiA⟩ := Finset.not_subset.mp h
      refine Or.inl fun j hj => mem_initialSegment.mpr ?_
      have hi := mem_initialSegment.mp hiB
      have hj' := (mem_filter.mp hj).2
      have hi' : q ≤ (R i).val := le_of_not_gt fun hlt =>
        hiA (mem_filter.mpr ⟨mem_univ _, hlt⟩)
      have hji : j < i := lt_of_not_ge fun hle =>
        (not_lt_of_ge (hi'.trans (R.monotone hle))) hj'
      exact (show j.val < i.val from hji).trans hi
  change (B.filter fun i => q ≤ (R i).val).card ≤ (C \ D).card
  rw [hBA]
  rcases hAB with h | h
  · rw [card_sdiff_of_subset h, Finset.card_sdiff, inter_comm D C, card_initialSegment hqM]
    rw [← hCD, card_map]
    rw [show B.card = k from card_initialSegment hkl]
    omega
  · simp [sdiff_eq_empty_iff_subset.mpr h]

/-- The single partial cell can cross to the right only when there is a
missing label in the prefix ending at that cell. -/
theorem embedding_partial_crossing {l M : ℕ} (R : Fin l ↪o Fin M)
    (i : Fin l) (hiM : i.val + 1 ≤ M) (hmove : i.val < (R i).val) :
    ((initialSegment M (i.val + 1)) \
      ((univ : Finset (Fin l)).map R.toEmbedding)).Nonempty := by
  have h := embedding_prefix_crossings R (k := i.val + 1) (q := i.val + 1)
    (by omega) le_rfl hiM
  apply card_pos.mp
  apply lt_of_lt_of_le _ h
  exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_initialSegment.mpr (by omega), by omega⟩⟩

/-- Sum the number of omitted labels in a fixed set over all retained sets.
Each omitted label leaves one fewer choice in the population. -/
theorem retained_omitted_count {α : Type*} [DecidableEq α] (P C : Finset α)
    (hC : C ⊆ P) (l : ℕ) :
    (∑ I ∈ P.powersetCard l, (C \ I).card) = C.card * (P.card - 1).choose l := by
  classical
  calc
    _ = ∑ I ∈ P.powersetCard l, ∑ j ∈ C, if j ∉ I then 1 else 0 := by
      apply sum_congr rfl
      intro I _
      rw [← sum_filter]
      simp only [sum_const, smul_eq_mul, mul_one, filter_notMem_eq_sdiff]
    _ = ∑ j ∈ C, (P.card - 1).choose l := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      rw [← sum_filter]
      have he : (P.powersetCard l).filter (fun I => j ∉ I) = (P.erase j).powersetCard l := by
        ext I
        simp only [mem_filter, mem_powersetCard]
        constructor
        · rintro ⟨⟨hIP, hc⟩, hnot⟩
          exact ⟨fun i hi => mem_erase.mpr ⟨fun he => hnot (he ▸ hi), hIP hi⟩, hc⟩
        · rintro ⟨hI, hc⟩
          exact ⟨⟨hI.trans (erase_subset ..), hc⟩, fun hjI => notMem_erase j P (hI hjI)⟩
      rw [he]
      simp [card_erase_of_mem (hC hj)]
    _ = _ := by simp

/-- Averaging the full-cell bound over the uniform retained sets gives a
counting form of the first crossing estimate in §19.5. -/
theorem retained_embedding_prefix_crossings {l M k q : ℕ}
    (hkl : k ≤ l) (hkq : k ≤ q) (hqM : q ≤ M) :
    (∑ I ∈ (slice M l).attach,
      let R := I.val.orderEmbOfFin (mem_powersetCard.mp I.property).2
      ((initialSegment l k).filter fun i => q ≤ (R i).val).card) ≤
        q * (M - 1).choose l := by
  classical
  calc
    _ ≤ ∑ I ∈ (slice M l).attach, ((initialSegment M q) \ I.val).card := by
      apply sum_le_sum
      intro I _
      let R := I.val.orderEmbOfFin (mem_powersetCard.mp I.property).2
      have hR := embedding_prefix_crossings R hkl hkq hqM
      dsimp [R] at hR
      rwa [map_orderEmbOfFin_univ] at hR
    _ = ∑ I ∈ slice M l, ((initialSegment M q) \ I).card :=
      sum_attach (slice M l) (fun I : Row M => ((initialSegment M q) \ I).card)
    _ = _ := by
      unfold slice
      rw [retained_omitted_count _ _ (subset_univ _) l, card_initialSegment hqM, card_univ,
        Fintype.card_fin]

end Window.Location
