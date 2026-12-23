module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# Statements: the conjectured maximum number of diamonds in a tournament is wrong

Self-contained definitions and statements. The proofs are in `Solution.lean`. Sources:
* W. Belkouche, A. Boussaïri, S. Lakhlifi, M. Zaidi, *Matricial characterization of tournaments
  with maximum number of diamonds*, arXiv:1906.04672, Conjecture 17 (p. 14).
* The same authors, *An exact extremal result for tournaments and 4-uniform hypergraphs*,
  arXiv:1802.07621, Conjecture 14, part 2 (p. 10).
-/

namespace TournamentDiamonds

/-- A tournament: between two distinct vertices there is exactly one arc, and there are no loops. -/
structure Tournament (V : Type*) where
  arc : V → V → Prop
  irrefl : ∀ v, ¬ arc v v
  oneArc : ∀ v w, v ≠ w → (arc v w ↔ ¬ arc w v)

namespace Tournament

variable {V : Type*}

/-- The vertex set `S` induces a diamond in `T`: it consists of a vertex `v` and the vertices of a
3-cycle `a → b → c → a`, and `v` dominates the 3-cycle or is dominated by it.
(The four vertices are then automatically distinct.) -/
def IsDiamond (T : Tournament V) (S : Set V) : Prop :=
  ∃ v a b c, S = {v, a, b, c} ∧ (T.arc a b ∧ T.arc b c ∧ T.arc c a) ∧
    ((T.arc v a ∧ T.arc v b ∧ T.arc v c) ∨ (T.arc a v ∧ T.arc b v ∧ T.arc c v))

/-- The hypergraph `H_T`: its hyperedges are the vertex sets which induce a diamond in `T`. -/
def diamonds (T : Tournament V) : Set (Set V) := {S | T.IsDiamond S}

/-- The number of diamonds in `T`. -/
noncomputable def diamondCount (T : Tournament V) : ℕ := T.diamonds.ncard

end Tournament

/-- `E` is the set of hyperedges of an `FF₄`-hypergraph on `V`: every hyperedge has 4 vertices, and
every set of 5 vertices contains 0 or exactly 2 hyperedges. -/
structure IsFF4 {V : Type*} (E : Set (Set V)) : Prop where
  uniform : ∀ e ∈ E, e.ncard = 4
  five : ∀ W : Set V, W.ncard = 5 →
    {e | e ∈ E ∧ e ⊆ W}.ncard = 0 ∨ {e | e ∈ E ∧ e ⊆ W}.ncard = 2

/-- The conjectured maximum `(n + 3)(n - 1)(n - 2)(n - 3) / 96`, as a rational number. -/
def conjecturedMax (n : ℕ) : ℚ := 1 / 96 * ((n : ℚ) + 3) * (n - 1) * (n - 2) * (n - 3)

/-- Conjecture 17 of arXiv:1906.04672 (p. 14): a tournament on `n ≡ 1 (mod 4)` vertices has at most
`(n + 3)(n - 1)(n - 2)(n - 3) / 96` diamonds. -/
def Conjecture17 : Prop :=
  ∀ n : ℕ, n % 4 = 1 → ∀ T : Tournament (Fin n), (T.diamondCount : ℚ) ≤ conjecturedMax n

/-- Conjecture 14, part 2, of arXiv:1802.07621 (p. 10): an `FF₄`-hypergraph on `n ≡ 1 (mod 4)`
vertices has at most `(n - 1)(n - 2)(n - 3)(n + 3) / 96` hyperedges. -/
def Conjecture14Part2 : Prop :=
  ∀ n : ℕ, n % 4 = 1 → ∀ E : Set (Set (Fin n)), IsFF4 E → (E.ncard : ℚ) ≤ conjecturedMax n

/-- The out-neighbours of each of the 17 vertices of the counterexample. -/
def out17 : Fin 17 → List (Fin 17) :=
  ![[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16],
    [4, 5, 8, 9, 11, 14, 16],
    [1, 5, 6, 9, 10, 11, 12],
    [1, 2, 8, 9, 10, 15, 16],
    [2, 3, 5, 10, 11, 13, 16],
    [3, 6, 8, 11, 12, 15, 16],
    [1, 3, 4, 9, 12, 13, 16],
    [1, 2, 3, 4, 5, 6, 14, 15],
    [2, 4, 6, 7, 9, 11, 13, 15],
    [4, 5, 7, 10, 12, 15, 16],
    [1, 5, 6, 7, 8, 13, 16],
    [3, 6, 7, 9, 10, 14, 16],
    [1, 3, 4, 7, 8, 10, 11],
    [0, 1, 2, 3, 5, 7, 9, 11, 12, 16],
    [2, 3, 4, 5, 6, 8, 9, 10, 12, 13],
    [1, 2, 4, 6, 10, 11, 12, 13, 14, 16],
    [2, 7, 8, 12, 14]]

/-- The counterexample: a tournament on 17 vertices. -/
def T17 : Tournament (Fin 17) where
  arc v w := w ∈ out17 v
  irrefl := by decide
  oneArc := by decide

/-- `C` is a skew conference matrix: a skew-symmetric integer matrix with zeros on the diagonal and
`±1` elsewhere, and `C Cᵀ = (m - 1) I`, where `m` is the order. -/
structure IsSkewConference {H : Type*} [Fintype H] [DecidableEq H] (C : Matrix H H ℤ) : Prop where
  zero : ∀ i, C i i = 0
  sign : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1
  skew : C.transpose = -C
  orth : C * C.transpose = ((Fintype.card H : ℤ) - 1) • (1 : Matrix H H ℤ)

/-- For every tournament, the vertex sets of its diamonds form an `FF₄`-hypergraph: every five
vertices contain 0 or exactly 2 diamonds. -/
theorem diamonds_isFF4 {V : Type*} (T : Tournament V) : IsFF4 T.diamonds := by
  sorry

/-- The tournament `T17` has 702 diamonds. -/
theorem diamondCount_T17 : T17.diamondCount = 702 := by
  sorry

/-- The conjectured maximum at `n = 17` is 700. -/
theorem conjecturedMax_17 : conjecturedMax 17 = 700 := by
  sorry

/-- **Conjecture 17 of arXiv:1906.04672 is false.** -/
theorem conjecture17_false : ¬ Conjecture17 := by
  sorry

/-- **Part 2 of Conjecture 14 of arXiv:1802.07621 is false.** -/
theorem conjecture14_part2_false : ¬ Conjecture14Part2 := by
  sorry

/-- **Exact excess.** A skew conference matrix of order `m ≥ 2` gives a tournament on `n = 4m + 1`
vertices with exactly `(n - 13) / 2` diamonds more than the conjectured maximum. This is positive for
`m ≥ 4`. -/
theorem excess_of_skewConference {m : ℕ} (hm : 2 ≤ m) (C : Matrix (Fin m) (Fin m) ℤ)
    (hC : IsSkewConference C) :
    ∃ T : Tournament (Fin (4 * m + 1)), (T.diamondCount : ℚ) =
      conjecturedMax (4 * m + 1) + (((4 * m + 1 : ℕ) : ℚ) - 13) / 2 := by
  sorry

/-- **Unconditional excess** at `n = 2 ^ k + 1` for every `k ≥ 4`, that is `n = 17, 33, 65, ...`. -/
theorem excess_at_powers (k : ℕ) (hk : 4 ≤ k) :
    ∃ T : Tournament (Fin (2 ^ k + 1)), (T.diamondCount : ℚ) =
      conjecturedMax (2 ^ k + 1) + (2 ^ (k - 1) - 6) := by
  sorry

/-- The bound of Conjecture 17 fails at arbitrarily large orders `n ≡ 1 (mod 4)`. -/
theorem conjecture17_fails_at_infinitely_many_orders (N : ℕ) :
    ∃ n, N ≤ n ∧ n % 4 = 1 ∧ ∃ T : Tournament (Fin n), conjecturedMax n < T.diamondCount := by
  sorry

/-- The bound of Conjecture 14, part 2, fails at arbitrarily large orders `n ≡ 1 (mod 4)`. -/
theorem conjecture14_part2_fails_at_infinitely_many_orders (N : ℕ) :
    ∃ n, N ≤ n ∧ n % 4 = 1 ∧ ∃ E : Set (Set (Fin n)), IsFF4 E ∧ conjecturedMax n < E.ncard := by
  sorry

end TournamentDiamonds
