module

public import QuarterLimit

@[expose] public section

open scoped Pointwise

private theorem periodFinset_eq_carrier {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (T : Finset G) :
    periodFinset T = FiniteKneser.carrier (FiniteKneser.period T) := by
  ext a
  simp only [periodFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    FiniteKneser.mem_carrier, FiniteKneser.period]

theorem kneserStatement_holds : KneserStatement := by
  constructor
  · intro G _ _ _ X Y hX hY
    dsimp only
    rw [periodFinset_eq_carrier, FiniteKneser.card_carrier]
    exact FiniteKneser.kneser X Y hX hY
  · intro G _ _ _ S hS j hj
    dsimp only
    change j * (S + periodFinset (j • S)).card ≤
      (j • S).card + (j - 1) * (periodFinset (j • S)).card
    rw [periodFinset_eq_carrier, FiniteKneser.card_carrier]
    have h := FiniteKneser.kneser_repeated S hS hj
    dsimp only at h
    omega

namespace EStarQuarterLimit

open Filter Topology in
/-- The quarter-limit on the congruence class of 6 modulo 12. -/
theorem quarter_limit_filter :
    Tendsto (fun n : ℕ => (F ⌊(2/3 : ℝ)*n⌋₊ n : ℝ)/(n : ℝ))
      (atTop ⊓ Filter.principal {n : ℕ | n % 12 = 6}) (𝓝 (1/4 : ℝ)) :=
  quarter_limit_filter_of_kneser kneserStatement_holds

#print axioms kneserStatement_holds
#print axioms quarter_limit_filter

end EStarQuarterLimit
