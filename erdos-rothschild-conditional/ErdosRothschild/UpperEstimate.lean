module

public import Mathlib
public import ErdosRothschild.Statement
public import ErdosRothschild.Normalisation

@[expose] public section

/-!
# The intermediate upper estimate (an explicit proposition)

`Upper r`: for large `n`, every extremal canonical host with small part `2 ≤ L ≤ 2r` and other parts
at least `L` has `(1 - 2^(-ε n)) · Fmax ≤ h(m; L)` (the literal `Normalisation.h`). `Main.upper` proves
it from the two published inputs; `Assembly` only consumes it.
-/

namespace ErdosRothschild.Assembly

open ErdosRothschild

/-- The upper estimate at `k = r + 1`, as an explicit proposition. -/
def Upper (r : ℕ) : Prop :=
  ∃ N : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, N ≤ n →
    ∀ (L : ℕ) (m : Fin r → ℕ), L + ∑ i, m i = n →
    2 ≤ L → L ≤ 2 * r → (∀ i, L ≤ m i) →
    F (r+1) (host L m) = Fmax (r+1) n →
    (1 - (2 : ℝ) ^ (-(ε * (n : ℝ)))) * (Fmax (r+1) n : ℝ) ≤ (Normalisation.h L m : ℝ)

end ErdosRothschild.Assembly
