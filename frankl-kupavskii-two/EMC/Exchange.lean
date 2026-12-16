module

public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-! Two connectivity lemmas for a uniform layer. -/
open Finset

namespace EMC

variable {α : Type*} [DecidableEq α] {U : Finset α} {k : ℕ} {P : Finset α → Prop}

/-- A property preserved by single exchanges is constant on the uniform layer. -/
theorem exchange_prop
    (hp : ∀ (X : Finset α) (i j : α), i ∉ X → j ∉ X →
      insert i X ∈ U.powersetCard k → insert j X ∈ U.powersetCard k →
      P (insert i X) → P (insert j X))
    {A B : Finset α} (hA : A ∈ U.powersetCard k) (hB : B ∈ U.powersetCard k)
    (h : P A) : P B := by
  by_cases he : A = B
  · exact he ▸ h
  obtain ⟨sA, cA⟩ := mem_powersetCard.mp hA
  obtain ⟨sB, cB⟩ := mem_powersetCard.mp hB
  obtain ⟨i, hi, hi'⟩ := not_subset.mp
    (show ¬ A ⊆ B from fun hs => he (eq_of_subset_of_card_le hs (by omega)))
  obtain ⟨j, hj, hj'⟩ := not_subset.mp
    (show ¬ B ⊆ A from fun hs => he (eq_of_subset_of_card_le hs (by omega)).symm)
  have hn : j ∉ A.erase i := fun hm => hj' (mem_of_mem_erase hm)
  have hC : insert j (A.erase i) ∈ U.powersetCard k := by
    refine mem_powersetCard.mpr ⟨insert_subset (sB hj) ((erase_subset _ _).trans sA), ?_⟩
    rw [card_insert_of_notMem hn, card_erase_add_one hi, cA]
  have hP := hp (A.erase i) i j (notMem_erase _ _) hn
  rw [insert_erase hi] at hP
  exact exchange_prop hp hC hB (hP hA hC h)
termination_by (A \ B).card
decreasing_by
  apply card_lt_card
  apply (ssubset_iff_of_subset ?_).mpr
  · exact ⟨i, mem_sdiff.mpr ⟨hi, hi'⟩, by
      simp only [mem_sdiff, mem_insert, notMem_erase, or_false]
      exact fun hh => hi' (hh.1.symm ▸ hj)⟩
  · intro a ha
    obtain ⟨ha, hb⟩ := mem_sdiff.mp ha
    rcases mem_insert.mp ha with h | h
    · exact (hb (h.symm ▸ hj)).elim
    · exact mem_sdiff.mpr ⟨mem_of_mem_erase h, hb⟩

/-- Disjointness connects the layer when at least one point is spare. -/
theorem disjoint_prop (hU : 2*k+1 ≤ U.card)
    (hp : ∀ X ∈ U.powersetCard k, ∀ Y ∈ U.powersetCard k, Disjoint X Y → P X → P Y)
    {A B : Finset α} (hA : A ∈ U.powersetCard k) (hB : B ∈ U.powersetCard k) :
    P A → P B := by
  refine exchange_prop ?_ hA hB
  intro X i j _ _ hi hj h
  have hc : k ≤ (U \ insert i (insert j X)).card := by
    apply le_trans _ (le_card_sdiff _ _)
    have := (mem_powersetCard.mp hj).2
    have := card_insert_le i (insert j X)
    omega
  obtain ⟨C, hC, cC⟩ := exists_subset_card_eq hc
  have mC : C ∈ U.powersetCard k := mem_powersetCard.mpr ⟨hC.trans sdiff_subset, cC⟩
  have hdis : Disjoint (insert i (insert j X)) C := by
    exact disjoint_left.mpr (fun _ hm hm' => (mem_sdiff.mp (hC hm')).2 hm)
  exact hp _ mC _ hj
    (hdis.mono_left (subset_insert _ _)).symm
    (hp _ hi _ mC (hdis.mono_left (insert_subset (mem_insert_self _ _)
      ((subset_insert _ _).trans (subset_insert _ _)))) h)

end EMC
