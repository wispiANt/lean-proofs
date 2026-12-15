module

public import FMS1.Cycbp.Basic
import all FMS1.Cycbp.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Support/Even/RE.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-!
# Support definition `ev.re`: the even exponent `rE n k = ⌈log_{k−1}(2n + k² − 5k)⌉`

`rE n k := Nat.clog (k - 1) (2 * n + k ^ 2 - 5 * k)`, with ℕ-subtraction parsed as
`(2 * n + k ^ 2) - 5 * k`. For `k ≥ 5` the subtraction never truncates (`k² ≥ 5k`); for `k = 4` it
truncates only at `n ∈ {0, 1}` (true values −4, −2), where `rE` is `Nat.clog 3 0 = 0`.
So for `4 ≤ k` and `2 ≤ n` the ℕ argument equals the integer `2n + k² − 5k` (`rE_arg_cast`).
Values: `k = 4`: `rE n 4 = 0, 0, 0, 1, 2, 2, 2, 3, …` for `n = 0, 1, 2, …`.
-/

namespace Cycbp

/-- The even exponent r(n,k) = ⌈log_{k−1}(2n + k² − 5k)⌉, as `Nat.clog`. -/
def rE (n k : ℕ) : ℕ := Nat.clog (k - 1) (2 * n + k ^ 2 - 5 * k)

/-- For `4 ≤ k` and `2 ≤ n` the truncated argument of `rE` is the integer `2n + k² − 5k`. -/
theorem rE_arg_cast {n k : ℕ} (hk : 4 ≤ k) (hn : 2 ≤ n) :
    ((2 * n + k ^ 2 - 5 * k : ℕ) : ℤ) = 2 * (n : ℤ) + (k : ℤ) ^ 2 - 5 * (k : ℤ) := by
  have h : 5 * k ≤ 2 * n + k ^ 2 := by nlinarith
  push_cast [h]
  ring

end Cycbp
