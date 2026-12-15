module

public import FMS1.Cycbp.PathFn
import all FMS1.Cycbp.PathFn

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Support/Even/Upper/NonBip/Fold.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-!
# Support definition `evn.fold`: walk functions, minimal odd walks, fold walks

A walk is a function `u : ℕ → V` with `u p ~ u (p+1)` for `p < L` (`WalkFn`).
`FoldWalk G u L c` (the shape of a shortest odd walk, Claim 6.7 of the paper in position form): `u` is a
walk of length `L` and two positions `p < q` carry the same vertex only if they are mirror images about the
fold edge `u c u (c+1)`, i.e. `p + q = 2c + 1`. In the paper's notation `ℓ = c`, `ℓ' = L − 1 − c`,
`v_j = u (c − j)`, `w_j = u (c + 1 + j)`; the mirror condition is "`v_j = w_{j'}` only if `j = j'`", and both
arms `u 0 … u c` and `u (c+1) … u L` are paths.
-/

namespace Cycbp

universe u

variable {V : Type u}

/-- `u 0, u 1, …, u L` is a walk of `G`. -/
def WalkFn (G : SimpleGraph V) (L : ℕ) (u : ℕ → V) : Prop :=
  ∀ p, p < L → G.Adj (u p) (u (p + 1))

/-- `u` is an odd walk of length `L` from `x` to `y`, and no odd walk from `x` to `y` is shorter. -/
structure MinOddWalk (G : SimpleGraph V) (x y : V) (L : ℕ) (u : ℕ → V) : Prop where
  odd : Odd L
  walk : WalkFn G L u
  start : u 0 = x
  stop : u L = y
  min : ∀ (L' : ℕ) (u' : ℕ → V), Odd L' → WalkFn G L' u' → u' 0 = x → u' L' = y → L ≤ L'

/-- A fold walk: a walk of length `L` whose only repeated vertices sit at mirror positions about the
fold edge `u c u (c+1)`. -/
structure FoldWalk (G : SimpleGraph V) (u : ℕ → V) (L c : ℕ) : Prop where
  walk : WalkFn G L u
  sym : ∀ p q, p < q → q ≤ L → u p = u q → p + q = 2 * c + 1

/-- The left arm `u 0 … u c` is injective. -/
theorem FoldWalk.ne_left {G : SimpleGraph V} {u : ℕ → V} {L c : ℕ} (h : FoldWalk G u L c) {p q : ℕ}
    (hpq : p < q) (hq : q ≤ c) (hqL : q ≤ L) : u p ≠ u q := fun e => by
  have := h.sym p q hpq hqL e
  omega

/-- The right arm `u (c+1) … u L` is injective. -/
theorem FoldWalk.ne_right {G : SimpleGraph V} {u : ℕ → V} {L c : ℕ} (h : FoldWalk G u L c) {p q : ℕ}
    (hp : c + 1 ≤ p) (hpq : p < q) (hq : q ≤ L) : u p ≠ u q := fun e => by
  have := h.sym p q hpq hq e
  omega

/-- A walk function gives a `SimpleGraph.Walk` of the same length. -/
theorem WalkFn.exists_walk {G : SimpleGraph V} {L : ℕ} {u : ℕ → V} (h : WalkFn G L u) :
    ∃ w : G.Walk (u 0) (u L), w.length = L := by
  obtain ⟨w, hw⟩ := exists_walk_fn (G := G) u L 0 (fun t ht => by simpa using h t ht)
  have hl : w.length = L := by
    have := congrArg List.length hw
    rw [SimpleGraph.Walk.length_support] at this
    simpa using this
  exact ⟨w.copy rfl (by simp), by simpa using hl⟩

end Cycbp
