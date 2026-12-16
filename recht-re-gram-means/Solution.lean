module

public import Gram

public section

/-!
# Proved solution

Comparator checks that each declaration below has exactly the statement of its counterpart in
`Challenge.lean` and uses only the permitted axioms. The proofs are in the `Gram` library:
`universal` and `range_C` in `Gram/Bounds.lean`, `Six.counterexample` in `Gram/Six.lean`, and
`six_sup`, `nonzero_sup` and `estimates` in `Gram/Results.lean`.
-/

open Matrix Finset Real
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace Gram

theorem universal_bound {n d m : ℕ} (A : Fin n → Mat d) (hn : m ≤ n) :
    q m n * ‖distinct A m‖ ≤ ‖iid A m‖ :=
  universal A hn

theorem C_range {n m : ℕ} (hm : 2 ≤ m) (hn : m ≤ n) :
    1 ≤ C m n ∧ q m n * C m n ≤ 1 :=
  range_C hm hn

theorem conjecture9_counterexample :
    ∃ X : Fin 6 → Mat 16, (∀ i, (X i).PosSemidef) ∧
      0 < ‖iid X 6‖ ∧ 1000080 * ‖iid X 6‖ < 1000000 * ‖distinct X 6‖ :=
  Six.counterexample

theorem C_six_six : 1 + (80 : ℝ)/1000000 < C 6 6 :=
  six_sup

theorem C_nonzero {m n : ℕ} (hm : 2 ≤ m) (hn : m ≤ n) :
    C m n = sSup {x : ℝ | ∃ d, ∃ X : Fin n → Mat d, X ≠ 0 ∧
      (∀ i, (X i).PosSemidef) ∧ x = ‖distinct X m‖ / ‖iid X m‖} :=
  nonzero_sup hm hn

theorem sharp_rates : ∃ K : ℝ, 0 < K ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
    (0 ≤ 1 - (C m n - 1) / (1/q m n - 1) ∧
      1 - (C m n - 1) / (1/q m n - 1) ≤ K * ((√n)⁻¹ + (m:ℝ)/n)) ∧
    (0 ≤ -log (q m n * C m n) ∧ -log (q m n * C m n) ≤
      K * min ((n:ℝ)^(1/3 : ℝ)) (√((n:ℝ)/(n-m+1 : ℕ)))) :=
  estimates

end Gram
