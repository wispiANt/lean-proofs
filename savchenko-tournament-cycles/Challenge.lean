module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Statements: Savchenko's conjecture on 8-cycles is false

Self-contained definitions and statements. The proofs are in `Solution.lean`. Source:
S. V. Savchenko, *On the number of 8-cycles for two particular regular
tournaments of order N with diametrically opposite local properties*, arXiv:2403.07629.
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

/-- `T` is doubly regular (p. 2 of the paper): `T` is regular, and for every vertex `v` the
subtournaments on the out-set and on the in-set of `v` are regular. -/
def DoublyRegular (T : Tournament V) : Prop :=
  T.Regular ∧ ∀ v, (T.induce {w | T.arc v w}).Regular ∧ (T.induce {w | T.arc w v}).Regular

/-- The number of directed simple cycles of length `m` in `T`. A directed cycle is given by its
successor map: a cyclic permutation `σ` which moves exactly `m` vertices, each of them along an
arc `v → σ v`. So each cycle is counted once, whatever its starting point. -/
noncomputable def cycleCount (T : Tournament V) (m : ℕ) : ℕ :=
  {σ : Equiv.Perm V | σ.IsCycle ∧ {v | σ v ≠ v}.ncard = m ∧ ∀ v, σ v ≠ v → T.arc v (σ v)}.ncard

/-- Reverse all arcs with both ends in `S`. -/
def reverseOn (T : Tournament V) (S : Set V) : Tournament V where
  arc v w := (v ∈ S ∧ w ∈ S ∧ T.arc w v) ∨ (¬ (v ∈ S ∧ w ∈ S) ∧ T.arc v w)
  irrefl v := by have := T.irrefl v; tauto
  oneArc v w h := by have := T.oneArc v w h; have := T.oneArc w v h.symm; tauto

/-- The regular locally transitive tournament `RLTₙ` of order `n = 2δ + 1` (p. 2 of the paper):
vertices are the residues modulo `n`, and `i → j` when `j - i ∈ {1, ..., δ}` modulo `n`. -/
def carousel (δ : ℕ) : Tournament (Fin (2 * δ + 1)) where
  arc i j := 1 ≤ (j - i).val ∧ (j - i).val ≤ δ
  irrefl v := by simp
  oneArc v w h := by
    -- The two nonzero differences have complementary representatives.
    have pos : ∀ x y : Fin (2 * δ + 1), x ≠ y → 1 ≤ (x - y).val :=
      fun _ _ e => Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_zero_iff.mpr (sub_ne_zero.mpr e))
    rw [and_iff_right (pos w v h.symm), and_iff_right (pos v w h),
      ← neg_sub w v, Fin.val_neg, ite_eq_right (sub_ne_zero.mpr h.symm),
      not_le, Nat.lt_sub_iff_add_lt]
    have bound (x : ℕ) : x ≤ δ ↔ δ + x < 2 * δ + 1 := by
      rw [Nat.two_mul, Nat.lt_succ_iff, Nat.add_le_add_iff_left]
    exact bound _

end Tournament

open Tournament

/-- Conjecture 1 (p. 13 of the paper): for every regular tournament `T` of sufficiently large
order `n`, `c₈(DRₙ) ≤ c₈(T) ≤ c₈(RLTₙ)`. Regular tournaments have odd order `n = 2δ + 1`.
A doubly regular tournament of order `n` need not exist (then the lower bound says nothing) and
need not be unique (then the lower bound is meant for each of them). -/
def Conjecture1 : Prop :=
  ∃ N : ℕ, ∀ δ : ℕ, N ≤ 2 * δ + 1 → ∀ T : Tournament (Fin (2 * δ + 1)), T.Regular →
    (∀ D : Tournament (Fin (2 * δ + 1)), D.DoublyRegular → D.cycleCount 8 ≤ T.cycleCount 8) ∧
    T.cycleCount 8 ≤ (carousel δ).cycleCount 8

/-- Counting cycles by closed injective sequences lists every cycle of length `m = k + 1` exactly
`m` times. (Indices are taken modulo `m`.) -/
theorem cycleCount_sequences {V : Type*} [Finite V] (T : Tournament V) (k : ℕ) (hk : 1 ≤ k) :
    (k + 1) * T.cycleCount (k + 1) =
      Nat.card {x : Fin (k + 1) → V // Function.Injective x ∧ ∀ i, T.arc (x i) (x (i + 1))} := by
  sorry

/-- Corollary 1 (p. 10 of the paper): the number of 8-cycles of a doubly regular tournament. -/
theorem doublyRegular_eight_cycles {V : Type*} [Fintype V] (D : Tournament V)
    (hD : D.DoublyRegular) (n : ℤ) (hn : n = Fintype.card V) :
    256 * 8 * (D.cycleCount 8 : ℤ) =
      (n + 1) * n * (n - 1) * (n - 3) ^ 2 * (n - 7) * (n ^ 2 - 7 * n + 1) := by
  sorry

/-- **Main theorem.** Reverse the arcs of a cyclic triangle in a doubly regular tournament of
order `n`. The result is regular, and `c₈` changes by `-3 (n - 3) (n - 7) (4 n² - 37 n + 29) / 64`. -/
theorem triangle_reversal {V : Type*} [Fintype V] (D : Tournament V) (hD : D.DoublyRegular)
    {a b c : V} (hab : D.arc a b) (hbc : D.arc b c) (hca : D.arc c a)
    (n : ℤ) (hn : n = Fintype.card V) :
    (D.reverseOn {a, b, c}).Regular ∧
    64 * (((D.reverseOn {a, b, c}).cycleCount 8 : ℤ) - (D.cycleCount 8 : ℤ)) =
      -(3 * (n - 3) * (n - 7) * (4 * n ^ 2 - 37 * n + 29)) := by
  sorry

/-- Doubly regular tournaments exist at every prime order `p ≡ 3 mod 4`. -/
theorem exists_doublyRegular_of_prime {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) :
    ∃ D : Tournament (Fin p), D.DoublyRegular := by
  sorry

/-- Doubly regular tournaments exist at arbitrarily large orders. -/
theorem doublyRegular_orders_unbounded (N : ℕ) :
    ∃ n, N ≤ n ∧ ∃ D : Tournament (Fin n), D.DoublyRegular := by
  sorry

/-- The lower bound fails at every order `n ≥ 11` at which a doubly regular tournament exists, for
every choice of `DRₙ`. -/
theorem lower_bound_fails {n : ℕ} (hn : 11 ≤ n) (D : Tournament (Fin n)) (hD : D.DoublyRegular) :
    ∃ T : Tournament (Fin n), T.Regular ∧ T.cycleCount 8 < D.cycleCount 8 := by
  sorry

/-- The lower half of the conjecture alone is false, also for large orders only. -/
theorem lower_half_false : ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ D T : Tournament (Fin n),
    D.DoublyRegular → T.Regular → D.cycleCount 8 ≤ T.cycleCount 8 := by
  sorry

/-- **Conjecture 1 is false.** -/
theorem conjecture1_false : ¬ Conjecture1 := by
  sorry

/-! ### Second result: 7-cycles -/

/-- The number of 7-cycles of a doubly regular tournament. -/
theorem doublyRegular_seven_cycles {V : Type*} [Fintype V] (D : Tournament V)
    (hD : D.DoublyRegular) (n : ℤ) (hn : n = Fintype.card V) :
    896 * (D.cycleCount 7 : ℤ) =
      (n + 1) * n * (n - 1) * (n - 3) * (n - 5) * (n ^ 2 - 6 * n + 1) := by
  sorry

/-- **Upper half of the 7-cycle bound (p. 3 of the paper), order at least 17.** The number of
7-cycles of a regular tournament is at most the polynomial `c₇(DRₙ)`, also when `n ≡ 1 mod 4`.
Equality holds exactly for the doubly regular tournaments. -/
theorem seven_cycles_upper {V : Type*} [Fintype V] (T : Tournament V) (hT : T.Regular)
    (n : ℤ) (hn : n = Fintype.card V) (h17 : 17 ≤ n) :
    896 * (T.cycleCount 7 : ℤ) ≤
      (n + 1) * n * (n - 1) * (n - 3) * (n - 5) * (n ^ 2 - 6 * n + 1) ∧
    (896 * (T.cycleCount 7 : ℤ) =
      (n + 1) * n * (n - 1) * (n - 3) * (n - 5) * (n ^ 2 - 6 * n + 1) ↔ T.DoublyRegular) := by
  sorry

/-- The same bound against an actual doubly regular tournament. -/
theorem seven_cycles_le {V : Type*} [Fintype V] (h17 : 17 ≤ Fintype.card V)
    (T D : Tournament V) (hT : T.Regular) (hD : D.DoublyRegular) :
    T.cycleCount 7 ≤ D.cycleCount 7 := by
  sorry

end SavchenkoEight
