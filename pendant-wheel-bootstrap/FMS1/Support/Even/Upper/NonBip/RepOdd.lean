module

public import FMS1.Support.Even.Upper.NonBip.Fold
import all FMS1.Support.Even.Upper.NonBip.Fold

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Support/Even/Upper/NonBip/RepOdd.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-!
# Support `evn.rep_odd`: on a shortest odd walk a repeated vertex recurs after an odd number of steps

If `u p = u q` with `p < q ≤ L` and `q − p` even, cutting out `u p … u q` leaves an odd walk `x → y` of
length `L − (q − p) < L` (paper, proof of Claim 6.7, l.931–932).
-/

namespace Cycbp

universe u

theorem MinOddWalk.rep_odd {V : Type u} {G : SimpleGraph V} {x y : V} {L : ℕ} {u : ℕ → V}
    (h : MinOddWalk G x y L u) {p q : ℕ} (hpq : p < q) (hq : q ≤ L) (he : u p = u q) :
    Odd (q - p) := by
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  set d := q - p with hd
  let u' : ℕ → V := fun t => if t < p then u t else u (t + d)
  have hwalk : WalkFn G (L - d) u' := by
    intro t ht
    simp only [u']
    by_cases h1 : t + 1 < p
    · rw [if_pos (by omega), if_pos h1]
      exact h.walk t (by omega)
    · by_cases h2 : t < p
      · rw [if_pos h2, if_neg h1]
        have : t + 1 + d = q := by omega
        rw [this, ← he, show p = t + 1 by omega]
        exact h.walk t (by omega)
      · rw [if_neg h2, if_neg h1, show t + 1 + d = t + d + 1 by omega]
        exact h.walk (t + d) (by omega)
  have h0 : u' 0 = x := by
    simp only [u']
    by_cases h0 : 0 < p
    · rw [if_pos h0, h.start]
    · rw [if_neg h0, show 0 + d = q by omega, ← he, show p = 0 by omega, h.start]
  have hL : u' (L - d) = y := by
    simp only [u']
    rw [if_neg (by omega), show L - d + d = L by omega, h.stop]
  have hO : Odd (L - d) := by
    obtain ⟨k, hk⟩ := h.odd
    obtain ⟨m, hm⟩ := hodd
    exact ⟨k - m, by omega⟩
  have := h.min (L - d) u' hO hwalk h0 hL
  omega

end Cycbp
