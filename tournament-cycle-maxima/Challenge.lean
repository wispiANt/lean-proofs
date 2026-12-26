module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Statements: tournaments with the most `m`-cycles, at odd orders

Self-contained definitions and statements. The proofs are in `Solution.lean`. Source:
S. V. Savchenko, arXiv:2403.19555, conjecture (14), p. 15: for each `m ≡ 1, 2, 3 mod 4` and
sufficiently large odd `n` for which (nearly) doubly regular tournaments exist, the maximum of `cₘ`
over all tournaments of order `n` is its maximum over the (nearly) doubly regular ones.

For fixed `m ≥ 5` with `4 ∤ m` and sufficiently large admissible `n ≡ 3 mod 4` we prove equality of maxima. For `m = 6` and `n ≡ 1 mod 4`
we give an explicit cubic upper bound on the gap. Exact equality at large orders in the
second case is left unresolved here.
-/

namespace SavchenkoEight

/-- A tournament: between two distinct vertices there is exactly one arc, and there are no loops. -/
structure Tournament (V : Type*) where
  arc : V → V → Prop
  irrefl : ∀ v, ¬ arc v v
  oneArc : ∀ v w, v ≠ w → (arc v w ↔ ¬ arc w v)

namespace Tournament

variable {V : Type*}

/-- `T` is regular: every vertex has as many out-neighbours as in-neighbours. -/
def Regular (T : Tournament V) : Prop :=
  ∀ v, {w | T.arc v w}.ncard = {w | T.arc w v}.ncard

/-- The subtournament of `T` on the vertex set `S`. -/
def induce (T : Tournament V) (S : Set V) : Tournament S where
  arc v w := T.arc v w
  irrefl v := T.irrefl v
  oneArc v w h := T.oneArc v w (fun e => h (Subtype.ext e))

/-- `T` is doubly regular (p. 4 of the paper): `T` is regular, and for every vertex `v` the
subtournaments on the out-set and on the in-set of `v` are regular. -/
def DoublyRegular (T : Tournament V) : Prop :=
  T.Regular ∧ ∀ v, (T.induce {w | T.arc v w}).Regular ∧ (T.induce {w | T.arc w v}).Regular

/-- The number of directed simple cycles of length `m` in `T`. A directed cycle is given by its
successor map: a cyclic permutation `σ` which moves exactly `m` vertices, each of them along an
arc `v → σ v`. So each cycle is counted once, whatever its starting point. -/
noncomputable def cycleCount (T : Tournament V) (m : ℕ) : ℕ :=
  {σ : Equiv.Perm V | σ.IsCycle ∧ {v | σ v ≠ v}.ncard = m ∧ ∀ v, σ v ≠ v → T.arc v (σ v)}.ncard

/-- `T` is near regular (arXiv:2403.19555, p. 3): the order `n` is even, half of the in-degrees are
`n / 2` and the others are `n / 2 - 1`. -/
def NearRegular (T : Tournament V) : Prop :=
  Even (Nat.card V) ∧
  2 * {v | 2 * {w | T.arc w v}.ncard = Nat.card V}.ncard = Nat.card V ∧
  ∀ v, 2 * {w | T.arc w v}.ncard = Nat.card V ∨ 2 * {w | T.arc w v}.ncard + 2 = Nat.card V

/-- `T` is nearly doubly regular (arXiv:2403.19555, p. 4, and arXiv:2403.07629, p. 3): `T` is
regular, and for every vertex `v` the subtournaments on the out-set and on the in-set of `v` are
near regular. For a finite nonempty tournament this forces the order to be `1` modulo `4`. -/
def NearlyDoublyRegular (T : Tournament V) : Prop :=
  T.Regular ∧
    ∀ v, (T.induce {w | T.arc v w}).NearRegular ∧ (T.induce {w | T.arc w v}).NearRegular

end Tournament

open Tournament

/-- Counting cycles by closed injective sequences lists every cycle of length `m = k + 1` exactly
`m` times. (Indices are taken modulo `m`.) -/
theorem cycleCount_sequences {V : Type*} [Finite V] (T : Tournament V) (k : ℕ) (hk : 1 ≤ k) :
    (k + 1) * T.cycleCount (k + 1) =
      Nat.card {x : Fin (k + 1) → V // Function.Injective x ∧ ∀ i, T.arc (x i) (x (i + 1))} := by
  sorry

/-- A doubly regular tournament with more than one vertex has order `3` modulo `4`. The exact comparison
below concerns orders `n ≡ 3 mod 4`. -/
theorem doublyRegular_order {V : Type*} [Fintype V] (D : Tournament V) (hD : D.DoublyRegular)
    (h2 : 2 ≤ Fintype.card V) : Fintype.card V % 4 = 3 := by
  sorry

/-- Doubly regular tournaments exist at every prime order `p ≡ 3 mod 4`. -/
theorem exists_doublyRegular_of_prime {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) :
    ∃ D : Tournament (Fin p), D.DoublyRegular := by
  sorry

/-- **Strict comparison.** Let `m ≥ 5` be fixed, not a multiple of four. In all large orders every
doubly regular tournament has more `m`-cycles than every tournament that is not doubly regular. -/
theorem cycles_lt_doublyRegular (m : ℕ) (h5 : 5 ≤ m) (h4 : ¬ 4 ∣ m) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ T D : Tournament (Fin n), D.DoublyRegular → ¬ T.DoublyRegular →
      T.cycleCount m < D.cycleCount m := by
  sorry

/-- **Main theorem.** For every fixed `m ≥ 5` with `4 ∤ m` there is `n₀` such that for every
`n ≥ n₀` with `n ≡ 3 mod 4` for which a doubly regular tournament of order `n` exists, every
tournament of order `n` with the most `m`-cycles is doubly regular. -/
theorem most_cycles_doublyRegular (m : ℕ) (h5 : 5 ≤ m) (h4 : ¬ 4 ∣ m) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → n % 4 = 3 → (∃ D : Tournament (Fin n), D.DoublyRegular) →
      ∀ T : Tournament (Fin n), (∀ T' : Tournament (Fin n), T'.cycleCount m ≤ T.cycleCount m) →
        T.DoublyRegular := by
  sorry

/-- **Conjecture (14) for `n ≡ 3 mod 4` and `m ≥ 5`.** The maximum of `cₘ` over all tournaments of
order `n` and its maximum over the doubly regular ones are the same number `M`. -/
theorem savchenko_14_three_mod_four (m : ℕ) (h5 : 5 ≤ m) (h4 : ¬ 4 ∣ m) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → n % 4 = 3 → (∃ D : Tournament (Fin n), D.DoublyRegular) →
      ∃ M : ℕ, IsGreatest {c | ∃ T : Tournament (Fin n), T.cycleCount m = c} M ∧
        IsGreatest {c | ∃ T : Tournament (Fin n), T.DoublyRegular ∧ T.cycleCount m = c} M := by
  sorry

/-- The theorem is not empty: at arbitrarily large orders the maximum of `cₘ` is attained, and
attained only by doubly regular tournaments. -/
theorem most_cycles_attained (m : ℕ) (h5 : 5 ≤ m) (h4 : ¬ 4 ∣ m) (N : ℕ) :
    ∃ n, N ≤ n ∧ n % 4 = 3 ∧ ∃ D : Tournament (Fin n), D.DoublyRegular ∧
      (∀ T : Tournament (Fin n), T.cycleCount m ≤ D.cycleCount m) ∧
      ∀ T : Tournament (Fin n), T.cycleCount m = D.cycleCount m → T.DoublyRegular := by
  sorry

/-- For every tournament `T` and every nearly doubly regular `S` of the same order
at least nine, the advantage of `T` over `S` at six is at most `5n(n−1)(n−5)/96`. -/
theorem six_cycles_ndr_gap {n : ℕ} (T S : Tournament (Fin n))
    (hS : S.NearlyDoublyRegular) (hn : 9 ≤ n) :
    384 * ((T.cycleCount 6 : ℤ) - S.cycleCount 6) ≤
      20 * (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 5) := by
  sorry

/-- Partial answer to (14). The first clause gives the exact equality for eligible
lengths on the doubly regular branch. The second bounds the difference between the
two actual maxima at length six on the nearly doubly regular branch. -/
theorem savchenko_14_partial :
    (∀ m : ℕ, 5 ≤ m → ¬ 4 ∣ m →
      ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → n % 4 = 3 → (∃ D : Tournament (Fin n), D.DoublyRegular) →
        ∃ M : ℕ, IsGreatest {c | ∃ T : Tournament (Fin n), T.cycleCount m = c} M ∧
          IsGreatest {c | ∃ T : Tournament (Fin n), T.DoublyRegular ∧ T.cycleCount m = c} M) ∧
    (∀ n : ℕ, 9 ≤ n → n % 4 = 1 → (∃ S : Tournament (Fin n), S.NearlyDoublyRegular) →
      ∃ M L : ℕ, IsGreatest {c | ∃ T : Tournament (Fin n), T.cycleCount 6 = c} M ∧
        IsGreatest {c | ∃ T : Tournament (Fin n), T.NearlyDoublyRegular ∧ T.cycleCount 6 = c} L ∧
        L ≤ M ∧ 384 * ((M : ℤ) - L) ≤ 20 * (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 5)) := by
  sorry

/- Additional results on Savchenko (12), (14), and the six-cycle polynomial. -/
theorem five_cycles_upper {V : Type*} [Fintype V] (T : Tournament V)
    (n : ℤ) (hn : n = Fintype.card V) (h4 : n % 4 = 1) (h9 : 9 ≤ n) :
    160 * (T.cycleCount 5 : ℤ) ≤ n * (n - 1) * (n ^ 3 - 4 * n ^ 2 + n - 14) ∧
    (160 * (T.cycleCount 5 : ℤ) = n * (n - 1) * (n ^ 3 - 4 * n ^ 2 + n - 14) ↔
      T.NearlyDoublyRegular) := by
  sorry

theorem five_cycles_extremizers {n : ℕ} (hn : 7 ≤ n) (T D : Tournament (Fin n)) :
    (D.DoublyRegular → T.cycleCount 5 ≤ D.cycleCount 5 ∧
      (T.cycleCount 5 = D.cycleCount 5 ↔ T.DoublyRegular)) ∧
    (D.NearlyDoublyRegular → T.cycleCount 5 ≤ D.cycleCount 5 ∧
      (T.cycleCount 5 = D.cycleCount 5 ↔ T.NearlyDoublyRegular)) := by
  sorry

theorem five_cycles_max :
    IsGreatest {c | ∃ T : Tournament (Fin 9), T.cycleCount 5 = c} 180 ∧
    IsGreatest {c | ∃ T : Tournament (Fin 13), T.cycleCount 5 = c} 1482 := by
  sorry

theorem six_cycles_upper {V : Type*} [Fintype V] (T : Tournament V)
    (n : ℤ) (hn : n = Fintype.card V) (h7 : 7 ≤ n) :
    384 * (T.cycleCount 6 : ℤ) ≤ (n + 1) * n * (n - 1) * (n - 3) * (n ^ 2 - 6 * n + 3) := by
  sorry

theorem six_cycles_eq_iff {V : Type*} [Fintype V] (T : Tournament V)
    (n : ℤ) (hn : n = Fintype.card V) (h8 : 8 ≤ n) :
    384 * (T.cycleCount 6 : ℤ) = (n + 1) * n * (n - 1) * (n - 3) * (n ^ 2 - 6 * n + 3) ↔
      T.DoublyRegular := by
  sorry

theorem six_cycles_tie_seven :
    ∃ T : Tournament (Fin 7), ¬ T.DoublyRegular ∧ T.cycleCount 6 = 35 := by
  sorry

theorem joint_cycles {V : Type*} [Fintype V] (T : Tournament V)
    (n : ℤ) (hn : n = Fintype.card V) (h9 : 9 ≤ n) :
    1920 * (T.cycleCount 6 : ℤ) +
      (2*n-13) * (n*(n-1)*(n^3-4*n^2+n-14) - 160 * (T.cycleCount 5 : ℤ)) ≤
      5 * ((n+1)*n*(n-1)*(n-3)*(n^2-6*n+3) - 4*n*(n-1)*(2*n-17)) := by
  sorry

theorem six_cycles_refined {V : Type*} [Fintype V] (T : Tournament V)
    (n : ℤ) (hn : n = Fintype.card V) (h4 : n % 4 = 1) (h9 : 9 ≤ n) :
    384 * (T.cycleCount 6 : ℤ) + 4*n*(n-1)*(2*n-17) ≤
      (n+1)*n*(n-1)*(n-3)*(n^2-6*n+3) := by
  sorry

theorem joint_ndr_comparison {n : ℕ} (T S : Tournament (Fin n))
    (hS : S.NearlyDoublyRegular) (hn : 9 ≤ n) :
    96 * ((T.cycleCount 6 : ℤ) - S.cycleCount 6) +
      8 * (2*(n : ℤ)-13) * ((S.cycleCount 5 : ℤ) - T.cycleCount 5) ≤
      (n : ℤ) * ((n : ℤ)-1) * (3*(n : ℤ)-8) := by
  sorry

theorem six_cycles_sharper_gap {n : ℕ} (T S : Tournament (Fin n))
    (hS : S.NearlyDoublyRegular) (hn : 9 ≤ n) :
    96 * ((T.cycleCount 6 : ℤ) - S.cycleCount 6) ≤
      (n : ℤ) * ((n : ℤ)-1) * (3*(n : ℤ)-8) := by
  sorry

theorem six_cycles_attained (N : ℕ) : ∃ n, N ≤ n ∧ ∃ D : Tournament (Fin n),
    D.DoublyRegular ∧ (∀ T : Tournament (Fin n), T.cycleCount 6 ≤ D.cycleCount 6) ∧
    384 * (D.cycleCount 6 : ℤ) =
      ((n : ℤ) + 1) * n * (n - 1) * (n - 3) * ((n : ℤ) ^ 2 - 6 * n + 3) := by
  sorry

theorem six_cycles_below_random_next {V : Type*} [Fintype V] (T : Tournament V)
    (n : ℤ) (hn : n = Fintype.card V) (h7 : 7 ≤ n) :
    384 * (T.cycleCount 6 : ℤ) < (n+1)*n*(n-1)*(n-2)*(n-3)*(n-4) := by
  sorry

theorem savchenko_14_strengthened :
    (∀ m : ℕ, 5 ≤ m → ¬ 4 ∣ m →
      ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → n % 4 = 3 → (∃ D : Tournament (Fin n), D.DoublyRegular) →
        ∃ M : ℕ, IsGreatest {c | ∃ T : Tournament (Fin n), T.cycleCount m = c} M ∧
          IsGreatest {c | ∃ T : Tournament (Fin n), T.DoublyRegular ∧ T.cycleCount m = c} M) ∧
    (∀ n : ℕ, 9 ≤ n → n % 4 = 1 → (∃ S : Tournament (Fin n), S.NearlyDoublyRegular) →
      ∃ M L : ℕ, IsGreatest {c | ∃ T : Tournament (Fin n), T.cycleCount 6 = c} M ∧
        IsGreatest {c | ∃ T : Tournament (Fin n), T.NearlyDoublyRegular ∧ T.cycleCount 6 = c} L ∧
        L ≤ M ∧ 96 * ((M : ℤ) - L) ≤ (n : ℤ) * ((n : ℤ) - 1) * (3 * (n : ℤ) - 8)) := by
  sorry

end SavchenkoEight
