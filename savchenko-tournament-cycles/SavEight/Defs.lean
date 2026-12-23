module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Tournaments and directed cycles

Definitions for S. V. Savchenko, *On the number of 8-cycles for two particular regular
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

end SavchenkoEight
