module

public import Diamonds.Seventeen
public import Diamonds.Orders

@[expose] public section

/-!
# The final theorems

The definitions are in `Diamonds/Defs.lean`. `Challenge.lean` repeats them with the statements.
-/

namespace TournamentDiamonds

/-- For every tournament, the vertex sets of its diamonds form an `FF₄`-hypergraph: every five
vertices contain 0 or exactly 2 diamonds. -/
theorem diamonds_isFF4 {V : Type*} (T : Tournament V) : IsFF4 T.diamonds :=
  T.isFF4_diamonds

/-- The tournament `T17` has 702 diamonds. -/
theorem diamondCount_T17 : T17.diamondCount = 702 :=
  T17_count

/-- The conjectured maximum at `n = 17` is 700. -/
theorem conjecturedMax_17 : conjecturedMax 17 = 700 :=
  conjecturedMax_values.2.2.2.2

/-- **Conjecture 17 of arXiv:1906.04672 is false.** -/
theorem conjecture17_false : ¬ Conjecture17 :=
  refute17.1

/-- **Part 2 of Conjecture 14 of arXiv:1802.07621 is false.** -/
theorem conjecture14_part2_false : ¬ Conjecture14Part2 :=
  refute17.2

/-- **Exact excess.** A skew conference matrix of order `m ≥ 2` gives a tournament on `n = 4m + 1`
vertices with exactly `(n - 13) / 2` diamonds more than the conjectured maximum. This is positive for
`m ≥ 4`. -/
theorem excess_of_skewConference {m : ℕ} (hm : 2 ≤ m) (C : Matrix (Fin m) (Fin m) ℤ)
    (hC : IsSkewConference C) :
    ∃ T : Tournament (Fin (4 * m + 1)), (T.diamondCount : ℚ) =
      conjecturedMax (4 * m + 1) + (((4 * m + 1 : ℕ) : ℚ) - 13) / 2 :=
  exists_excess hC (Fintype.card_fin m) hm

/-- **Unconditional excess** at `n = 2 ^ k + 1` for every `k ≥ 4`, that is `n = 17, 33, 65, ...`. -/
theorem excess_at_powers (k : ℕ) (hk : 4 ≤ k) :
    ∃ T : Tournament (Fin (2 ^ k + 1)), (T.diamondCount : ℚ) =
      conjecturedMax (2 ^ k + 1) + (2 ^ (k - 1) - 6) :=
  exists_powers k hk

/-- The bound of Conjecture 17 fails at arbitrarily large orders `n ≡ 1 (mod 4)`. -/
theorem conjecture17_fails_at_infinitely_many_orders (N : ℕ) :
    ∃ n, N ≤ n ∧ n % 4 = 1 ∧ ∃ T : Tournament (Fin n), conjecturedMax n < T.diamondCount :=
  fails_beyond N

/-- The bound of Conjecture 14, part 2, fails at arbitrarily large orders `n ≡ 1 (mod 4)`. -/
theorem conjecture14_part2_fails_at_infinitely_many_orders (N : ℕ) :
    ∃ n, N ≤ n ∧ n % 4 = 1 ∧ ∃ E : Set (Set (Fin n)), IsFF4 E ∧ conjecturedMax n < E.ncard :=
  let ⟨n, h, h', T, hT⟩ := fails_beyond N
  ⟨n, h, h', T.diamonds, T.isFF4_diamonds, hT⟩

end TournamentDiamonds
