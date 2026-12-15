module

public import FMS1.Support.Even.Upper.NonBip.OddWalk
import all FMS1.Support.Even.Upper.NonBip.OddWalk
public import FMS1.Support.Even.Upper.NonBip.RepSum
import all FMS1.Support.Even.Upper.NonBip.RepSum

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Support/Even/Upper/NonBip/ExistsFold.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-!
# Support `evn.exists_fold`: Claim 6.7 in position form

Connected, non-bipartite `G`, `x ≠ y`: there is a fold walk `u` of odd length `L` with fold `c`, `c < L`,
`L ≤ 2c + 1` (i.e. `ℓ' ≤ ℓ`), joining `x` and `y` in one of the two directions.
Route: `evn.odd_walk` and `Nat.find` give a `MinOddWalk`; if it has a repeated pair, all repeated pairs have
the same odd sum `s = 2c + 1` (`evn.rep_odd`, `evn.rep_sum`); if `s < L` reverse the walk (`p ↦ L − p`,
sum `2L − s`). With no repeated pair take `c = L − 1`.
-/

namespace Cycbp

universe u

namespace ExistsFoldAux

theorem exists_minOddWalk {V : Type u} {G : SimpleGraph V} (hconn : G.Connected)
    (hnb : ¬ G.Colorable 2) (x y : V) : ∃ (L : ℕ) (u : ℕ → V), MinOddWalk G x y L u := by
  classical
  have hex : ∃ n, ∃ u : ℕ → V, Odd n ∧ WalkFn G n u ∧ u 0 = x ∧ u n = y := by
    obtain ⟨L, u, h1, h2, h3, h4⟩ := exists_odd_walkFn hconn hnb x y
    exact ⟨L, u, h1, h2, h3, h4⟩
  obtain ⟨u, h1, h2, h3, h4⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, u, ⟨h1, h2, h3, h4, fun L' u' o w s t => Nat.find_min' hex ⟨u', o, w, s, t⟩⟩⟩

end ExistsFoldAux

open ExistsFoldAux in
theorem exists_foldWalk {V : Type u} {G : SimpleGraph V} (hconn : G.Connected)
    (hnb : ¬ G.Colorable 2) {x y : V} (hxy : x ≠ y) :
    ∃ (u : ℕ → V) (L c : ℕ), FoldWalk G u L c ∧ Odd L ∧ c < L ∧ L ≤ 2 * c + 1 ∧
      ((u 0 = x ∧ u L = y) ∨ (u 0 = y ∧ u L = x)) := by
  obtain ⟨L, u, h⟩ := exists_minOddWalk hconn hnb x y
  have hL : L % 2 = 1 := Nat.odd_iff.mp h.odd
  by_cases hr : ∃ p q, p < q ∧ q ≤ L ∧ u p = u q
  · obtain ⟨p0, q0, h0, hq0, he0⟩ := hr
    have hs : (q0 - p0) % 2 = 1 := Nat.odd_iff.mp (h.rep_odd h0 hq0 he0)
    rcases le_or_gt L (p0 + q0) with hsL | hsL
    · refine ⟨u, L, (p0 + q0 - 1) / 2, ⟨h.walk, fun p q hpq hq he => ?_⟩, h.odd, by omega,
        by omega, Or.inl ⟨h.start, h.stop⟩⟩
      have := h.rep_sum hpq hq he h0 hq0 he0
      omega
    · refine ⟨fun t => u (L - t), L, (2 * L - (p0 + q0) - 1) / 2, ⟨fun t ht => ?_,
        fun p q hpq hq he => ?_⟩, h.odd, by omega, by omega, Or.inr ⟨?_, ?_⟩⟩
      · have := (h.walk (L - (t + 1)) (by omega)).symm
        rwa [show L - (t + 1) + 1 = L - t by omega] at this
      · have := h.rep_sum (p := L - q) (q := L - p) (by omega) (by omega) he.symm h0 hq0 he0
        omega
      · simpa using h.stop
      · simpa using h.start
  · refine ⟨u, L, L - 1, ⟨h.walk, fun p q hpq hq he => absurd ⟨p, q, hpq, hq, he⟩ hr⟩, h.odd,
      by omega, by omega, Or.inl ⟨h.start, h.stop⟩⟩

end Cycbp
