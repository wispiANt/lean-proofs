module

public import FranklWangUniform.Models

@[expose] public section

namespace FranklWangUniform

open Finset

variable {n k : ℕ} {F : Family n}

theorem empty_of_lt_two (hk : k < 2) (hu : Uniform k F) (hi : ThreeWise F) : F = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro A hA
  have ha := mem_layer.mp (hu hA)
  have h := hi A hA A hA A hA
  simp only [inter_self, ha] at h
  omega

private theorem pair_in_all_of_distinct (hk : k ≤ 3) (hu : Uniform k F) (hi : ThreeWise F)
    {A B : Finset (Fin n)} (hA : A ∈ F) (hB : B ∈ F) (hne : A ≠ B) :
    (A ∩ B).card = 2 ∧ F ⊆ star k (A ∩ B) := by
  have ha := mem_layer.mp (hu hA)
  have hb := mem_layer.mp (hu hB)
  have hinter : (A ∩ B).card < k := by
    have hle := card_le_card (inter_subset_left : A ∩ B ⊆ A)
    by_contra! hge
    have hEq : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by omega)
    have hab : A ⊆ B := hEq ▸ inter_subset_right
    exact hne (eq_of_subset_of_card_le hab (by omega))
  have h2 := hi A hA A hA B hB
  simp only [inter_self] at h2
  have hcard : (A ∩ B).card = 2 := by omega
  refine ⟨hcard, ?_⟩
  intro C hc
  apply mem_filter.mpr
  refine ⟨hu hc, ?_⟩
  have h := hi A hA B hB C hc
  have heq : A ∩ B ∩ C = A ∩ B :=
    eq_of_subset_of_card_le inter_subset_left (by omega)
  exact heq ▸ inter_subset_right

theorem smallRanks_bound (hr : InRange n k) (hk : k ≤ 3)
    (hu : Uniform k F) (hi : ThreeWise F) : F.card ≤ starSize n k := by
  by_cases h : F.card ≤ 1
  · have hpos : 0 < starSize n k := Nat.choose_pos (by have := hr.2.1; omega)
    omega
  · obtain ⟨A, hA, B, hB, hne⟩ := one_lt_card.mp (by omega : 1 < F.card)
    obtain ⟨hcard, hsub⟩ := pair_in_all_of_distinct hk hu hi hA hB hne
    exact (card_le_card hsub).trans_eq (star_card hcard hr.1)

theorem smallRanks_classify (hr : InRange n k) (hk : k ≤ 3)
    (hu : Uniform k F) (hi : ThreeWise F) (heq : F.card = starSize n k) :
    IsExtremalModel k F := by
  left
  have htwo := hr.1
  rcases (show k = 2 ∨ k = 3 by omega) with rfl | rfl
  · have hf : F.card = 1 := by simpa [starSize] using heq
    obtain ⟨A, hA⟩ := card_pos.mp (by omega : 0 < F.card)
    have ha := mem_layer.mp (hu hA)
    refine ⟨A, ha, eq_of_subset_of_card_le ?_ ?_⟩
    · intro B hB
      have hab := card_le_one.mp hf.le A hA B hB
      exact mem_filter.mpr ⟨hu hB, hab.subset⟩
    · rw [star_card ha (by decide), heq]
  · have hn := hr.2.2.1
    have hf : F.card = n - 2 := by simpa [starSize] using heq
    obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.mp (by omega : 1 < F.card)
    obtain ⟨hcard, hsub⟩ := pair_in_all_of_distinct hk hu hi hA hB hAB
    refine ⟨A ∩ B, hcard, eq_of_subset_of_card_le hsub ?_⟩
    rw [star_card hcard (by decide), heq]

/-- Combine the small ranks with the bound and classification for `4 ≤ k`. -/
theorem main_of_large_ranks
    (bound : ∀ {n k} {F : Family n}, InRange n k → 4 ≤ k → Uniform k F →
      ThreeWise F → F.card ≤ starSize n k)
    (classify : ∀ {n k} {F : Family n}, InRange n k → 4 ≤ k → Uniform k F →
      ThreeWise F → F.card = starSize n k → IsExtremalModel k F) :
    MainBound ∧ MainEquality := by
  constructor
  · intro n k hr F hu hi
    by_cases hk : 4 ≤ k
    · exact bound hr hk hu hi
    · exact smallRanks_bound hr (by omega) hu hi
  · intro n k hr F
    refine ⟨?_, models_attain hr⟩
    rintro ⟨hu, hi, heq⟩
    by_cases hk : 4 ≤ k
    · exact classify hr hk hu hi heq
    · exact smallRanks_classify hr (by omega) hu hi heq

end FranklWangUniform
