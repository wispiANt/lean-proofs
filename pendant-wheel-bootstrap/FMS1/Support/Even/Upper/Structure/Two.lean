module

public import FMS1.Cycbp.CyclePend
import all FMS1.Cycbp.CyclePend

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Support/Even/Upper/Structure/Two.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-!
# Support `evs.two`: in a `C_k`-stable graph, an off-cycle vertex sees every second cycle vertex

`S` stable (`step k S = S`), `c` an injective labelling of a `k`-cycle of `S`. If `u` is off the cycle
and adjacent to `c_j`, then `u` is adjacent to `c_i` for every `i ≡ j (mod 2)` (iterate `mv_two_up`;
`c` is `k`-periodic, so going down is going up by `k - 2` when `k` is even).
-/

namespace Cycbp

universe u

theorem stable_two {V : Type u} {k : ℕ} (hk : 0 < k) (hk4 : 4 ≤ k) (heven : Even k)
    {S : SimpleGraph V} (hst : step k S = S) {c : Fin k → V} (hc : Function.Injective c)
    (hcyc : CycOf hk c S) {x : V} (hx : Off c x) {j i : ℤ} (hxj : S.Adj x (cyc hk c j))
    (hij : Even (i - j)) : S.Adj x (cyc hk c i) := by
  have key : ∀ m : ℤ, S.Adj x (cyc hk c (j + 2 * m)) := by
    intro m
    induction m using Int.induction_on with
    | zero => simpa using hxj
    | succ n ih =>
      have := mv_two_up hk hc hcyc (by omega) hx ih
      rw [hst] at this
      rwa [show j + 2 * ((n : ℤ) + 1) = j + 2 * (n : ℤ) + 2 by ring]
    | pred n ih =>
      have := mv_two_down hk hc hcyc (by omega) hx ih
      rw [hst] at this
      rwa [show j + 2 * (-(n : ℤ) - 1) = j + 2 * -(n : ℤ) - 2 by ring]
  obtain ⟨m, hm⟩ := hij
  have := key m
  rwa [show j + 2 * m = i by omega] at this

end Cycbp
