module

public import FMS1.Cycbp.Sylvester
import all FMS1.Cycbp.Sylvester
public import Mathlib.Tactic.LinearCombination

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Support/Even/Upper/SigEven.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-!
# Support `evu.sig_even`: even Sylvester bound

For even `k ≥ 4`, every even integer `X > F' = k²/2 − 3k + 2` (stated as `k² − 6k + 4 < 2X`) lies in
`Σ = {α(k−2) + βk}`.
-/

namespace Cycbp

theorem inSig_of_even_gt {k : ℕ} (hk : 4 ≤ k) (heven : Even k) {X : ℤ} (hX : Even X)
    (hgt : (k : ℤ) ^ 2 - 6 * (k : ℤ) + 4 < 2 * X) : InSig k X := by
  obtain ⟨m, hm⟩ := heven
  obtain ⟨Y, rfl⟩ := hX
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 2 := ⟨m - 2, by omega⟩
  subst hm
  push_cast at hgt
  have hY0 : 0 ≤ Y := by nlinarith
  obtain ⟨y, rfl⟩ : ∃ y : ℕ, Y = y := ⟨Y.toNat, by omega⟩
  have hge : p * (p + 1) ≤ y := by
    have : ((p : ℤ) * (p + 1)) ≤ y := by nlinarith
    exact_mod_cast this
  have hq : p ≤ y / (p + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hge
  have hr : y % (p + 1) < p + 1 := Nat.mod_lt _ (by omega)
  have hqr : y % (p + 1) ≤ y / (p + 1) := by omega
  have hdm : (p + 1) * (y / (p + 1)) + y % (p + 1) = y := Nat.div_add_mod y (p + 1)
  have hdmZ : ((p : ℤ) + 1) * ((y / (p + 1) : ℕ) : ℤ) + ((y % (p + 1) : ℕ) : ℤ) = (y : ℤ) := by
    exact_mod_cast hdm
  refine ⟨y / (p + 1) - y % (p + 1), y % (p + 1), ?_⟩
  rw [Nat.cast_sub hqr]
  generalize y / (p + 1) = q at hdmZ ⊢
  generalize y % (p + 1) = r at hdmZ ⊢
  push_cast
  linear_combination (-2 : ℤ) * hdmZ

end Cycbp
