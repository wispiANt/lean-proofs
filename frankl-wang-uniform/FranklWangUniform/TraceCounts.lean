module

public import FranklWangUniform.Models

@[expose] public section

namespace FranklWangUniform

open Finset

variable {n j : ℕ} {Q S : Finset (Fin n)} {v : Fin n}

/-- Counts the layer members with a prescribed trace `S` on `Q`. -/
theorem trace_count (hS : S ⊆ Q) :
    ((layer n j).filter fun A => A ∩ Q = S).card =
      if S.card ≤ j then (n - Q.card).choose (j - S.card) else 0 := by
  by_cases h : S.card ≤ j
  · rw [ite_eq_left h, card_exact_trace S hS h]
  · rw [ite_eq_right h, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro A hA
    obtain ⟨hAj, he⟩ := mem_filter.mp hA
    have hs := card_le_card (inter_subset_left : A ∩ Q ⊆ A)
    rw [he, mem_layer.mp hAj] at hs
    exact h hs

/-- When the removed coordinate is present, refine the trace to include it. -/
theorem trace_with_removed_count (hS : S ⊆ Q) (hv : v ∉ Q) :
    ((layer n j).filter fun A => A ∩ Q = S ∧ v ∈ A).card =
      if S.card + 1 ≤ j then (n - (Q.card + 1)).choose (j - (S.card + 1)) else 0 := by
  have he :
      (layer n j).filter (fun A => A ∩ Q = S ∧ v ∈ A) =
        (layer n j).filter fun A => A ∩ insert v Q = insert v S := by
    ext A
    simp only [mem_filter]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨h, hvA⟩
      ext x
      simp only [mem_inter, mem_insert]
      have hh : x ∈ S ↔ x ∈ A ∧ x ∈ Q := by rw [← h, mem_inter]
      by_cases hx : x = v
      · subst x; simp [hvA]
      · simp [hx, hh]
    · intro h
      have hvA := (mem_inter.mp (h ▸ mem_insert_self v S)).1
      refine ⟨?_, hvA⟩
      ext x
      have hh : x ∈ A ∧ (x = v ∨ x ∈ Q) ↔ x = v ∨ x ∈ S := by
        simpa only [mem_inter, mem_insert] using (show x ∈ A ∩ insert v Q ↔ x ∈ insert v S by rw [h])
      by_cases hhx : x = v
      · subst x; simp [hv, show v ∉ S from fun h => hv (hS h)]
      · simpa [hhx] using hh
  rw [he, trace_count (insert_subset_insert _ hS), card_insert_of_notMem hv,
    card_insert_of_notMem (fun h => hv (hS h))]

end FranklWangUniform
