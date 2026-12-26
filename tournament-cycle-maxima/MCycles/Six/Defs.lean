module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Tournaments and directed cycles

Definitions for S. V. Savchenko, *On the number of 8-cycles for two particular regular
tournaments of order N with diametrically opposite local properties*, arXiv:2403.07629.
-/

namespace SixGap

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

end Tournament

end SixGap
