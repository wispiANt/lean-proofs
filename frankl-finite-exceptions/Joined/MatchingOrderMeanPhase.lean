module

public import Joined.MatchingPartRecovery
public import Joined.MatchingUniformPrefixPhase

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The exact mean phase can be computed before projecting the
full order to its central prefix. -/
theorem matching_mean_linear_phase_orders {n k : ℕ} (c : Fin n → ℝ) (S : ℝ)
    (hk : k ≤ n) :
    let X (o : Equiv.Perm (Fin n)) : SlicePoint n k :=
      ⟨orderedPrefix o k,mem_powersetCard.mpr ⟨subset_univ _,prefix_permutation_card o hk⟩⟩
    ((∑ π : Equiv.Perm (Fin n), (∑ o : Equiv.Perm (Fin n), matchingLinearPhase c S π (X o))/
      (Fintype.card (Equiv.Perm (Fin n)) : ℂ))/(Fintype.card (Equiv.Perm (Fin n)) : ℂ)) =
      matchingMeanLinearPhase (k := k) c S := by
  classical
  intro X
  have H (π : Equiv.Perm (Fin n)) := uniform_order_prefix_phase hk (matchingLinearPhase c S π)
  have hSum :
      (∑ π : Equiv.Perm (Fin n), (∑ o : Equiv.Perm (Fin n), matchingLinearPhase c S π (X o)) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℂ)) =
      ∑ π : Equiv.Perm (Fin n), (∑ Y : SlicePoint n k, matchingLinearPhase c S π Y) /
        (Fintype.card (SlicePoint n k) : ℂ) :=
    sum_congr rfl fun π _ => H π
  rw [hSum]
  unfold matchingMeanLinearPhase
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,mul_comm (a := (Fintype.card (Equiv.Perm (Fin n)) : ℂ))]
  simp only [← sum_div,div_div]

end WindowRanks
