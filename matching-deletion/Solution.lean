module

public import MatchingDeletion

public section
namespace Hypergraph

/-- Conjecture 4.3 of Clow, Haxell and Mohar is false for `r = 3`. -/
theorem not_weakLovaszMatchingConjectureFor_three : ¬ WeakLovaszMatchingConjectureFor 3 := by
  exact not_weakLovaszMatchingConjectureFor_of_three_le (by decide)

/-- A tripartite 3-uniform hypergraph on 33 vertices with matching number 8 in which reducing the
matching number by one costs exactly 3 vertices and reducing it by two costs exactly 5. The
conjecture would need cost at most 2 or at most 4 respectively. -/
theorem exists_deletion_costs_three_five :
    ∃ H : Hypergraph (Fin 33), V(H) = Set.univ ∧ H.IsPartite 3 ∧ H.matchingNum = 8 ∧
      IsLeast (H.deletionSizes 1) 3 ∧ IsLeast (H.deletionSizes 2) 5 := by
  obtain ⟨H, v, part, _, hm, _, p⟩ := exists_deletion_profile
    (r := 3) (C := 3) (n := 11) (by decide) (by decide) (by decide)
  exact ⟨H, v, part, hm, p 1 (by decide) (by decide), p 2 (by decide) (by decide)⟩

end Hypergraph
