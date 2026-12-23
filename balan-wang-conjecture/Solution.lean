module

public import BalanWang.Main

@[expose] public section

/-!
# Proofs of the statements in `Challenge.lean`

The definitions come from `BalanWang/Defs.lean`; Comparator checks that they agree with those in
`Challenge.lean`.
-/

namespace BalanWang

/-- The polylogarithmic relaxation is false. -/
theorem polylog_bound_false : ¬ PolylogBound :=
  not_polylogBound

/-- It already fails for excess `k = 3`. -/
theorem polylog_bound_false_at_three : ¬ PolylogBoundAt 3 :=
  not_polylogBoundAt_three

/-- The arXiv version, with a constant independent of `n`, is false. -/
theorem conjecture_5_2_arxiv_false : ¬ ArxivConjecture :=
  not_arxivConjecture

/-- Quantitative form. For some `η, c > 0` there are arbitrarily large `n` and `n × (n+3)` real
matrices with orthonormal rows, columns of norm at most one, and `τ(F) ≥ c n^(-5/2 + η)`. -/
theorem exists_well_conditioned_excess_three :
    ∃ η : ℝ, 0 < η ∧ ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ 1 ≤ n ∧
      ∃ F : Matrix (Fin n) (Fin (n + 3)) ℝ, F * F.transpose = 1 ∧ (∀ j, ‖column F j‖ ≤ 1) ∧
        c * (n : ℝ) ^ (-(5 / 2) + η) ≤ tau F :=
  large_tau

end BalanWang
