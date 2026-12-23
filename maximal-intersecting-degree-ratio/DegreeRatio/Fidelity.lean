module

public import DegreeRatio.Basic

@[expose] public section

/-! Checks of the definitions: `Admissible` is maximality under inclusion, small examples, and the
ranks excluded from the conjecture. Not used by the main proofs. -/

open Finset
namespace DegreeRatio

/-- `Admissible` is the same as: intersecting, `r`-uniform, covering, and not properly contained in
another intersecting `r`-uniform family. This needs `0 < r`. -/
theorem admissible_iff_maximal {n r : ℕ} (hr : 0 < r) (F : Finset (Finset (Fin n))) :
    Admissible r F ↔
      ((∀ A ∈ F, A.card = r) ∧ (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty)) ∧
      (∀ x, ∃ A ∈ F, x ∈ A) ∧
      ∀ G : Finset (Finset (Fin n)), F ⊆ G → (∀ A ∈ G, A.card = r) →
        (∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty) → G = F := by
  constructor
  · intro h
    refine ⟨⟨h.uniform, h.intersecting⟩, h.covers, fun G hFG hG hI => ?_⟩
    refine Subset.antisymm (fun S hS => ?_) hFG
    by_contra hSF
    obtain ⟨A, hA, hAS⟩ := h.maximal S (hG S hS) hSF
    exact (hI A (hFG hA) S hS).ne_empty hAS
  · rintro ⟨⟨hu, hi⟩, hc, hm⟩
    refine ⟨hu, hi, fun S hS hSF => ?_, hc⟩
    by_contra hno
    have hno' : ∀ A ∈ F, (A ∩ S).Nonempty := fun A hA =>
      nonempty_iff_ne_empty.2 fun h => hno ⟨A, hA, h⟩
    have hSS : (S ∩ S).Nonempty := by rw [inter_self]; exact card_pos.1 (by omega)
    have := hm (insert S F) (subset_insert _ _)
      (fun A hA => (mem_insert.1 hA).elim (fun h => h ▸ hS) (hu A)) (by
        intro A hA B hB
        rcases mem_insert.1 hA with h1 | h1 <;> rcases mem_insert.1 hB with h2 | h2
        · rw [h1, h2]; exact hSS
        · rw [h1, inter_comm]; exact hno' B h2
        · rw [h2]; exact hno' A h1
        · exact hi A h1 B h2)
    exact hSF (this ▸ mem_insert_self S F)

/-- The triangle on three points. -/
def triangle : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}, {1, 2}}

example : Admissible 2 triangle := ⟨by decide, by decide, by decide, by decide⟩
example : ∀ x, degree triangle x = 2 := by decide
example : maxDegree triangle = 2 := by decide

/-- The star on four points. -/
def star4 : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {0, 3}}

example : Admissible 2 star4 := ⟨by decide, by decide, by decide, by decide⟩
example : degree star4 0 = 3 ∧ degree star4 1 = 1 := by decide
example : maxDegree star4 = 3 := by decide
/-- Removing an edge destroys maximality. -/
example : ¬ Admissible 2 ({{0, 1}, {0, 2}} : Finset (Finset (Fin 3))) :=
  fun h => absurd (h.maximal {1, 2} (by decide) (by decide)) (by decide)

/-- On two or more points there is no admissible family of rank at most one, so `M` is a junk
value there. -/
theorem not_admissible_of_le_one {n r : ℕ} (hr : r ≤ 1) (hn : 2 ≤ n)
    (F : Finset (Finset (Fin n))) : ¬ Admissible r F := by
  intro h
  obtain ⟨A, hA, h0⟩ := h.covers ⟨0, by omega⟩
  obtain ⟨B, hB, h1⟩ := h.covers ⟨1, by omega⟩
  obtain ⟨x, hx⟩ := h.intersecting A hA B hB
  rw [mem_inter] at hx
  have e0 := card_le_one.1 ((h.uniform A hA).le.trans hr) _ h0 _ hx.1
  have e1 := card_le_one.1 ((h.uniform B hB).le.trans hr) _ h1 _ hx.2
  have := e0.trans e1.symm
  simp [Fin.ext_iff] at this

end DegreeRatio
