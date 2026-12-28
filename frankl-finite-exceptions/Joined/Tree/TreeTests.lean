module

public import Mathlib.Tactic
public import Joined.Window.Defs

@[expose] public section

open Finset Window

namespace WindowTree

/-- Right-shifting a target needs no extra exchanges when its repair belongs
to a shifted family. The repair shifts only when it contains the removed
label and lacks the added one. -/
theorem shifted_repair {n : ℕ} {D : Family n} (hD : Shifted D)
    {X Y : Row n} {x y : Fin n} (hY : Y ∈ D) (hx : x ∈ X) (hy : y ∉ X)
    (hxy : x < y) :
    ∃ Y' ∈ D, (rightShift X x y \ Y').card ≤ (X \ Y).card := by
  by_cases h₁ : x ∈ Y
  · by_cases h₂ : y ∈ Y
    · refine ⟨Y, hY, card_le_card ?_⟩
      grind [rightShift]
    · refine ⟨rightShift Y x y, hD Y x y hY h₁ h₂ hxy, card_le_card ?_⟩
      grind [rightShift]
  · by_cases h₂ : y ∈ Y
    · refine ⟨Y, hY, card_le_card ?_⟩
      grind [rightShift]
    · refine ⟨Y, hY, ?_⟩
      have hs : rightShift X x y \ Y = insert y ((X \ Y).erase x) := by
        ext a
        simp [rightShift, Finset.mem_sdiff]
        grind
      rw [hs, card_insert_of_notMem, card_erase_of_mem (mem_sdiff.mpr ⟨hx, h₁⟩)]
      · exact Nat.sub_add_cancel (card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hx, h₁⟩⟩)
          |> le_of_eq
      · grind

/-- A real success at a completed group. Each target is a row of size d
with inside rank at most upper; the repairs have a single total budget.
Artificial successes are supplied separately at the bottom offset. -/
def upperRankRepair {n : ℕ} (D : Family n) (inside : Row n)
    (b d upper budget : ℕ) (pool : Row n) : Prop :=
  ∃ targets repairs : Fin b → Row n,
    univ.biUnion targets = pool ∧ Pairwise (fun i j => Disjoint (targets i) (targets j)) ∧
    (∀ i, (targets i).card = d ∧ (targets i ∩ inside).card ≤ upper) ∧
    (∀ i, repairs i ∈ D) ∧ (∑ i, (targets i \ repairs i).card) ≤ budget

/-- The completed group's real passing test is nested toward smaller inside
rank and is shifted within either part. -/
theorem upperRankRepair_shift {n b d upper budget : ℕ} {D : Family n} {inside pool : Row n}
    {x y : Fin n} (hD : Shifted D) (hx : x ∈ pool) (hy : y ∉ pool)
    (hxy : x < y) (hparts : y ∈ inside → x ∈ inside)
    (hpass : upperRankRepair D inside b d upper budget pool) :
    upperRankRepair D inside b d upper budget (rightShift pool x y) := by
  obtain ⟨targets, repairs, hpool, hdis, hrank, hmem, hbudget⟩ := hpass
  obtain ⟨i, _, hix⟩ := mem_biUnion.mp (hpool ▸ hx)
  have hy' (j : Fin b) : y ∉ targets j := by
    intro h
    apply hy
    rw [← hpool]
    exact mem_biUnion.mpr ⟨j, mem_univ _, h⟩
  have hx' (j : Fin b) (hj : j ≠ i) : x ∉ targets j :=
    fun h => disjoint_left.mp (hdis hj) h hix
  obtain ⟨R, hR, hcost⟩ := shifted_repair hD (hmem i) hix (hy' i) hxy
  let T := Function.update targets i (rightShift (targets i) x y)
  let S := Function.update repairs i R
  have hT (j : Fin b) (hj : j ≠ i) : T j = targets j := Function.update_of_ne hj ..
  have hS (j : Fin b) (hj : j ≠ i) : S j = repairs j := Function.update_of_ne hj ..
  have hTi : T i = rightShift (targets i) x y := Function.update_self _ _ _
  have hSi : S i = R := Function.update_self _ _ _
  refine ⟨T, S, ?_, ?_, ?_, ?_, ?_⟩
  · ext a
    rw [rightShift, mem_insert, mem_erase]
    constructor
    · intro ha
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp ha
      by_cases hji : j = i
      · subst j
        rw [hTi, rightShift, mem_insert, mem_erase] at hj
        exact hj.imp id (fun h => ⟨h.1, hpool ▸ mem_biUnion.mpr ⟨i, mem_univ _, h.2⟩⟩)
      · rw [hT j hji] at hj
        right
        exact ⟨fun he => hx' j hji (he ▸ hj), hpool ▸ mem_biUnion.mpr ⟨j, mem_univ _, hj⟩⟩
    · rintro (rfl | ⟨hne, ha⟩)
      · exact mem_biUnion.mpr ⟨i, mem_univ _, by simp [hTi, rightShift]⟩
      · obtain ⟨j, _, hj⟩ := mem_biUnion.mp (hpool ▸ ha)
        refine mem_biUnion.mpr ⟨j, mem_univ _, ?_⟩
        by_cases hji : j = i
        · subst j
          simp [hTi, rightShift, hne, hj]
        · rwa [hT _ hji]
  · intro j k hjk
    have hdisj (l : Fin b) (hl : l ≠ i) : Disjoint (T i) (T l) := by
      rw [hTi, hT l hl, rightShift]
      exact disjoint_insert_left.mpr ⟨hy' l, (hdis hl.symm).mono_left (erase_subset ..)⟩
    by_cases hj : j = i
    · subst j
      exact hdisj k hjk.symm
    · by_cases hk : k = i
      · subst k
        exact (hdisj j hj).symm
      · simpa only [hT j hj, hT k hk] using hdis hjk
  · intro j
    by_cases hj : j = i
    · subst j
      rw [hTi]
      refine ⟨?_, ?_⟩
      · rw [rightShift, card_insert_of_notMem (fun h => hy' _ (mem_of_mem_erase h)),
          card_erase_of_mem hix, Nat.sub_add_cancel (card_pos.mpr ⟨x, hix⟩)]
        exact (hrank i).1
      · refine le_trans ?_ (hrank i).2
        by_cases hinside : y ∈ inside
        · have heq : rightShift (targets i) x y ∩ inside =
              insert y ((targets i ∩ inside).erase x) := by
            ext a
            simp [rightShift, hinside]
          have hmem' := mem_inter.mpr ⟨hix, hparts hinside⟩
          rw [heq, card_insert_of_notMem (fun h => hy' _ ((mem_inter.mp (mem_of_mem_erase h)).1)),
            card_erase_of_mem hmem', Nat.sub_add_cancel (card_pos.mpr ⟨x, hmem'⟩)]
        · exact card_le_card (by grind [rightShift])
    · simpa only [hT j hj] using hrank j
  · intro j
    by_cases hj : j = i
    · subst j
      rwa [hSi]
    · simpa only [hS j hj] using hmem j
  · refine (sum_le_sum fun j _ => ?_).trans hbudget
    by_cases hj : j = i
    · subst j
      simpa only [hTi, hSi] using hcost
    · simp only [hT j hj, hS j hj, le_refl]

end WindowTree
