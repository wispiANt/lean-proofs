module

public import MatchingDeletion
import Mathlib.Tactic

public section

/-!
# Proofs of the statements of `Challenge.lean`
-/

namespace Hypergraph

open MatchingDeletion

/-- Conjecture 4.3 of Clow, Haxell and Mohar is false for `r = 3`. -/
theorem not_weakLovaszMatchingConjectureFor_three : ¬ WeakLovaszMatchingConjectureFor 3 := by
  intro h
  obtain ⟨k, h1, h2, S, -, hS, hle⟩ := h 33 Ex Ex_isPartite Ex_nonempty
  rw [Ex_matchingNum] at hle
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · have := le_matchingNum_delete (m := 8) hS (by norm_num) (by norm_num) (by norm_num)
    exact absurd ((add_le_add_left this _).trans hle) (by decide)
  · have := le_matchingNum_delete (m := 7) hS (by norm_num) (by norm_num) (by norm_num)
    exact absurd ((add_le_add_left this _).trans hle) (by decide)

/-- A tripartite 3-uniform hypergraph on 33 vertices with matching number 8 in which reducing the
matching number by one costs exactly 3 vertices and reducing it by two costs exactly 5. The
conjecture would need cost at most 2 or at most 4 respectively. -/
theorem exists_deletion_costs_three_five :
    ∃ H : Hypergraph (Fin 33), V(H) = Set.univ ∧ H.IsPartite 3 ∧ H.matchingNum = 8 ∧
      IsLeast (H.deletionSizes 1) 3 ∧ IsLeast (H.deletionSizes 2) 5 := by
  refine ⟨Ex, rfl, Ex_isPartite, Ex_matchingNum,
    ⟨⟨three, Set.subset_univ _, encard_three, ?_⟩, ?_⟩,
    ⟨⟨five, Set.subset_univ _, encard_five, ?_⟩, ?_⟩⟩
  · rw [Ex_matchingNum]
    exact (add_le_add_left delete_three _).trans (by decide)
  · rintro d ⟨S, -, rfl, hle⟩
    by_contra! hlt
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hlt.ne_top
    rw [← hn] at hlt
    have hn3 : n < 3 := by exact_mod_cast hlt
    rw [Ex_matchingNum] at hle
    have := le_matchingNum_delete (m := 8) hn.symm (by norm_num) (by omega) (by omega)
    exact absurd ((add_le_add_left this _).trans hle) (by decide)
  · rw [Ex_matchingNum]
    exact (add_le_add_left delete_five _).trans (by decide)
  · rintro d ⟨S, -, rfl, hle⟩
    by_contra! hlt
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hlt.ne_top
    rw [← hn] at hlt
    have hn5 : n < 5 := by exact_mod_cast hlt
    rw [Ex_matchingNum] at hle
    have := le_matchingNum_delete (m := 7) hn.symm (by norm_num) (by omega) (by omega)
    exact absurd ((add_le_add_left this _).trans hle) (by decide)

end Hypergraph
