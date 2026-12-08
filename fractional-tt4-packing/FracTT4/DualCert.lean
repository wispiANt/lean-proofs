module

public import FracTT4.Defs

@[expose] public section

namespace FracTT4
open Finset

section Real

open scoped Classical

/-! ### Decidable certificate form

A marked 8-tournament with `v = 7` is given by a Boolean matrix `a`. The local LP is
`min Σ_{u<7} y{u,7}` subject to `y ≥ 0`, `y(Q) ≥ 1` for each TT4 `Q`, and the seven swap rows
`y(V∖{u}) - y(V∖{7}) ≥ 0` (`u ≠ 7`), with `y` indexed by unordered pairs. `DualOK a μ ν` says
that `(μ, ν)` is a feasible dual of value at least `3/4`: `μ ≥ 0` on TT4 rows, `ν ≥ 0` on swap
rows, and for every pair `{i,j}` the combined row coefficient is at most the objective
coefficient `[j = 7]`. Weak duality turns it into the bound. `DualOK` is decidable (finite sums
of rationals over `Fin 8`).

How the certificates plug in (`FracTT4.Local8`). The data is the 58,368 marked cases `(T₇, N)`:
`T₇` one of the 456 isomorphism-class representatives of 7-tournaments on `{0,…,6}`, `N` the
out-neighbourhood of `7`, each with a rational dual `(μ, ν)` (checked exactly by
`FracTT4.Local8.Check.check`). Coverage of every labeled 7-tournament by the representatives is
certified by one-vertex extension (for each class representative on `k` vertices and each
out-neighbourhood of a new vertex: the index of its class on `k+1` vertices and a relabeling;
about 2,000 checks for `k ≤ 6`). `decide +kernel` checks the fixed finite certificate rows and class-extension/relabeling
witnesses on list-based data, not the real-valued `Local8` or a search for multipliers; `local8_of_dual` then needs relabeling invariance of the LP and weak duality, proved by
hand. The hypothesis of `local8_of_dual` ranges over all Boolean matrices, so it is not meant
to be decided by brute force. -/

/-- `a` is a tournament on `Fin 8` given as a Boolean matrix. -/
def IsTourB (a : Fin 8 → Fin 8 → Bool) : Prop :=
  (∀ u, a u u = false) ∧ ∀ u v, u ≠ v → a u v = !a v u

instance (a : Fin 8 → Fin 8 → Bool) : Decidable (IsTourB a) := by
  unfold IsTourB; infer_instance

/-- `Q` spans a TT4 of the Boolean tournament `a`. -/
def IsTT4B (a : Fin 8 → Fin 8 → Bool) (Q : Finset (Fin 8)) : Prop :=
  Q.card = 4 ∧ ∀ x ∈ Q, ∀ y ∈ Q, ∀ z ∈ Q, a x y = true → a y z = true → a x z = true

instance (a : Fin 8 → Fin 8 → Bool) : DecidablePred (IsTT4B a) := fun Q => by
  unfold IsTT4B; infer_instance

/-- Coefficient of the pair `{i,j}` in the swap row `y(V∖{u}) - y(V∖{7})`. -/
def swapCoef (u i j : Fin 8) : ℚ :=
  (if i ≠ u ∧ j ≠ u then 1 else 0) - (if i ≠ 7 ∧ j ≠ 7 then 1 else 0)

/-- `(μ, ν)` is a feasible dual of value at least `3/4` for the local LP of `(a, v = 7)`. -/
def DualOK (a : Fin 8 → Fin 8 → Bool) (μ : Finset (Fin 8) → ℚ) (ν : Fin 8 → ℚ) : Prop :=
  (∀ Q, 0 ≤ μ Q) ∧ (∀ u, 0 ≤ ν u) ∧
  (∀ i j : Fin 8, i < j →
    (∑ Q ∈ (univ : Finset (Finset (Fin 8))).filter (IsTT4B a),
        if i ∈ Q ∧ j ∈ Q then μ Q else 0) +
      (∑ u ∈ univ.erase (7 : Fin 8), ν u * swapCoef u i j) ≤ if j = 7 then 1 else 0) ∧
  3 / 4 ≤ ∑ Q ∈ (univ : Finset (Finset (Fin 8))).filter (IsTT4B a), μ Q

instance (a : Fin 8 → Fin 8 → Bool) (μ : Finset (Fin 8) → ℚ) (ν : Fin 8 → ℚ) :
    Decidable (DualOK a μ ν) := by
  unfold DualOK; infer_instance


end Real

end FracTT4
