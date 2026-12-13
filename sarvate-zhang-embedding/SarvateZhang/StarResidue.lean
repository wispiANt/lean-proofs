module

public import SarvateZhang.CountingCongruence
public import SarvateZhang.EmptyLayer
public import SarvateZhang.FillsFour

@[expose] public section

namespace SarvateZhang

/-- At sizes congruent to four, any new-pair partition into canonical stars
and triangles supplies a completion at the actual index. -/
theorem works_of_starPartition_mod_four {m n lam s : ℕ} (h : OpenClass m n lam)
    (hs : s % 6 = 4) (hs10 : 10 ≤ s) (hn : s ≤ n - 1)
    (hP : NewPairPartition lam s m (· = .star)) : Works m n lam s := by
  have hn5 := h.2.2.1
  have hlam := h.2.2.2
  apply works_of_shapeFills hP
  intro sh hsh _
  change sh = .star at hsh
  subst sh
  exact oddStarFill hs hs10 (by omega) (by omega) (by omega)
    (emptyLayer_four hs hn5 (by omega))

/-- The counting predicate provides exactly the budget and congruences that
the star certificates use when the number of new points is four modulo six. -/
theorem countingPred_star_budget_mod_four {m n lam s : ℕ} (h : OpenClass m n lam)
    (hs : s % 6 = 4) (hn : s ≤ n - 1) (hp : CountingPred m n lam s) :
    m % 2 = lam % 2 ∧ (s / 2 + 1) * m ≤ s.choose 2 * lam ∧
      ((s / 2 + 1) * m) % 3 = (s.choose 2 * lam) % 3 := by
  have hpair : countingGroupPairs n lam s = s / 2 + 1 := by
    rw [countingGroupPairs_residue h.2.2.1 hn, show s % 3 = 1 by omega,
      show s / 2 % 3 = 2 by omega]
    simp
  have hc := countingPred_residual_congr h hp
  have hb := hp.2.2.1
  rw [hpair, Nat.mul_comm m, Nat.mul_comm lam] at hc hb
  exact ⟨by have := h.2.1; have := h.2.2.2; omega, hb, hc⟩

#print axioms works_of_starPartition_mod_four
#print axioms countingPred_star_budget_mod_four

end SarvateZhang
