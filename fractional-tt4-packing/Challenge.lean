module

public import Mathlib

@[expose] public section

/-!
# Fractional packings of transitive 4-tournaments (TT4)

`ν₄*(T)` is the fractional TT4-packing number of a tournament `T`: the largest total weight of
nonnegative weights on the TT4 copies of `T` such that every arc carries load at most `1`.
`f n` is its minimum over all tournaments on `Fin n`. `t₇(n)` is the Turán number
(edges of the balanced complete 7-partite graph on `n` vertices).

Statements:
* `FracTT4.nu4Star_ge` (main theorem): `ν₄*(T) ≥ (3/4) (C(n,2) - t₇(n))` for every `n` and `T`.
* `FracTT4.nu4Star_ge_exact`, `FracTT4.nu4Star_exact_attained`, `FracTT4.f_exact`:
  for `n ≤ 16`, `f n = C(n,2) - t₇(n)` (a lower bound for every `T`, and a `T` attaining it).
* `FracTT4.local8`: the eight-vertex local lemma `L(0) ≥ 3/4` (min-inside-weight rule),
  stated over real covers exactly as the proof uses it.

Encoding. A tournament on `Fin n` is an irreflexive relation `adj` (`adj u v` is the arc
`u → v`) with exactly one arc between two distinct vertices, as in the TT3 package. A TT4 copy
is a 4-set `Q` of vertices on which `adj` is transitive; its arc set is `arcsIn T Q`, the arcs
of `T` with both ends in `Q` (a TT4 copy in a tournament is determined by its vertex set).
-/

namespace FracTT4

open Finset

section Real

open scoped Classical

/-- A tournament on `Fin n`: `adj u v` means the arc `u → v`. -/
structure Tournament (n : ℕ) where
  adj : Fin n → Fin n → Prop
  irrefl : ∀ u, ¬ adj u u
  tour : ∀ u v, u ≠ v → (adj u v ↔ ¬ adj v u)

variable {n : ℕ}

/-- The arcs of `T` with both ends in `X`. -/
noncomputable def arcsIn (T : Tournament n) (X : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (X ×ˢ X).filter (fun p => T.adj p.1 p.2)

/-- `Q` spans a transitive 4-tournament: four vertices on which `adj` is transitive. -/
def IsTT4 (T : Tournament n) (Q : Finset (Fin n)) : Prop :=
  Q.card = 4 ∧ ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, T.adj a b → T.adj b c → T.adj a c

/-- The vertex sets of the TT4 copies of `T`. -/
noncomputable def tt4 (T : Tournament n) : Finset (Finset (Fin n)) :=
  (univ : Finset (Finset (Fin n))).filter (IsTT4 T)

/-- Load of the weights `w` on the arc `e`: total weight of the TT4 copies whose arc set
contains `e`. -/
noncomputable def load (T : Tournament n) (w : Finset (Fin n) → ℝ) (e : Fin n × Fin n) : ℝ :=
  ∑ Q ∈ tt4 T, if e ∈ arcsIn T Q then w Q else 0

/-- `w` is a fractional TT4 packing: nonnegative, and load at most `1` on every arc. -/
def IsPacking (T : Tournament n) (w : Finset (Fin n) → ℝ) : Prop :=
  (∀ Q, 0 ≤ w Q) ∧ ∀ e ∈ arcsIn T univ, load T w e ≤ 1

/-- Total weight of a packing (only TT4 copies count). -/
noncomputable def value (T : Tournament n) (w : Finset (Fin n) → ℝ) : ℝ :=
  ∑ Q ∈ tt4 T, w Q

/-- `ν₄*(T)`: the supremum of the values of fractional TT4 packings. The set is nonempty
(`w = 0`) and bounded above by `#(tt4 T)` (each copy has an arc, so `w Q ≤ 1`); the feasible
region restricted to the TT4 coordinates is a compact polytope, so the supremum is attained
and equals the LP optimum. Weights off the TT4 coordinates do not affect load or value. -/
noncomputable def nu4Star (T : Tournament n) : ℝ :=
  sSup {x : ℝ | ∃ w, IsPacking T w ∧ value T w = x}

/-- `f n`: the minimum of `ν₄*` over all tournaments on `Fin n`. -/
noncomputable def f (n : ℕ) : ℝ :=
  ⨅ T : Tournament n, nu4Star T

/-- Part sizes of the balanced 7-partition of `n`: `n % 7` parts of size `n / 7 + 1`, the rest
of size `n / 7`. -/
def part (n : ℕ) (i : Fin 7) : ℕ :=
  n / 7 + if (i : ℕ) < n % 7 then 1 else 0

/-- The Turán number `t₇(n)`: edges of the balanced complete 7-partite graph on `n` vertices. -/
def turan7 (n : ℕ) : ℕ :=
  ∑ i : Fin 7, ∑ j : Fin 7, if i < j then part n i * part n j else 0

/-- **Main theorem.** Every tournament on `n` vertices has `ν₄*(T) ≥ (3/4)(C(n,2) - t₇(n))`. -/
theorem nu4Star_ge (T : Tournament n) :
    (3 / 4 : ℝ) * ((n.choose 2 : ℝ) - turan7 n) ≤ nu4Star T := by
  sorry

/-- **Exact values, lower bound.** For `n ≤ 16`, every tournament has
`ν₄*(T) ≥ C(n,2) - t₇(n)`. -/
theorem nu4Star_ge_exact (hn : n ≤ 16) (T : Tournament n) :
    (n.choose 2 : ℝ) - turan7 n ≤ nu4Star T := by
  sorry

/-- **Exact values, attained.** For `n ≤ 16`, some tournament (a balanced blow-up of the
quadratic-residue tournament on 7 vertices) has `ν₄*(T) = C(n,2) - t₇(n)`. -/
theorem nu4Star_exact_attained (hn : n ≤ 16) :
    ∃ T : Tournament n, nu4Star T = (n.choose 2 : ℝ) - turan7 n := by
  sorry

/-- **Exact values.** `f n = C(n,2) - t₇(n)` for `n ≤ 16`. -/
theorem f_exact (hn : n ≤ 16) : f n = (n.choose 2 : ℝ) - turan7 n := by
  sorry

/-! ## The eight-vertex local lemma `L(0) ≥ 3/4` -/

/-- `y` is a fractional TT4 cover: all ordered-pair weights are nonnegative, and the arcs of every
TT4 copy have total weight at least `1`. Non-arc entries can be set to zero and do not enter any sum. -/
def IsCover (T : Tournament n) (y : Fin n × Fin n → ℝ) : Prop :=
  (∀ e, 0 ≤ y e) ∧ ∀ Q ∈ tt4 T, 1 ≤ ∑ e ∈ arcsIn T Q, y e

/-- Weight of `y` on the arcs inside `X`. -/
noncomputable def inside (T : Tournament n) (y : Fin n × Fin n → ℝ) (X : Finset (Fin n)) : ℝ :=
  ∑ e ∈ arcsIn T X, y e

/-- Weight of `y` on the arcs at `v` (the link of `v`). -/
noncomputable def link (T : Tournament n) (y : Fin n × Fin n → ℝ) (v : Fin n) : ℝ :=
  ∑ e ∈ (arcsIn T univ).filter (fun e => e.1 = v ∨ e.2 = v), y e

/-- **Local lemma `L(0) ≥ 3/4`.** In a tournament on 8 vertices with a marked vertex `v`, let
`y` be a fractional TT4 cover such that `S = V \ {v}` has the minimum inside weight among the
seven-sets (min-inside-weight rule; ties allowed). Then the link of `v` into `S` has weight
at least `3/4`. Applied to each `S + v` (`v ∉ S`) for a global minimum-inside seven-set `S`, it
gives the deletion recurrence `f(n) ≥ f(n-7) + 3(n-7)/4`. -/
def Local8 : Prop :=
  ∀ (T : Tournament 8) (y : Fin 8 × Fin 8 → ℝ) (v : Fin 8), IsCover T y →
    (∀ u, inside T y (univ.erase v) ≤ inside T y (univ.erase u)) → 3 / 4 ≤ link T y v

theorem local8 : Local8 := by
  sorry

end Real

end FracTT4
