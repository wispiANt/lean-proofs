module

public import Joined.PrivateCutoffRankSum

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Each private cutoff stays inside the full rank window. -/
theorem private_cutoff_abs_bound {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (o : ChainOrders b) (u : Fin f.count) :
    |(f.cutoff o u : ℝ)| ≤ M := by
  have ht := hf.2.2 u
  obtain ⟨h₁,h₂⟩ := clippedCutoff_bounds (-(M : ℤ)) L ht.2.2.2.2.2.2.1
    (fun j => f.test u j ((chainOfOrders o).row j) = true)
  change -(M : ℤ) ≤ f.cutoff o u at h₁
  change f.cutoff o u ≤ L at h₂
  apply abs_le.mpr
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂.trans ht.2.2.2.2.2.2.2.1⟩

/-- Conditioning a private cutoff on any finite collection of orders
preserves its uniform absolute bound. -/
theorem private_cutoff_conditional_abs_bound {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (S : Finset (ChainOrders b)) :
    |𝔼 o ∈ S, ∑ u, f.weight u*(f.cutoff o u : ℝ)| ≤ M := by
  have h (o : ChainOrders b) : |∑ u, f.weight u*(f.cutoff o u : ℝ)| ≤ M := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ u, f.weight u*(M : ℝ) := by
        apply sum_le_sum
        intro u _
        rw [abs_mul,abs_of_nonneg (hf.1 u)]
        exact mul_le_mul_of_nonneg_left (private_cutoff_abs_bound f hf o u) (hf.1 u)
      _ = _ := by rw [← sum_mul,hf.2.1,one_mul]
  by_cases hS : S.Nonempty
  · refine (abs_expect_le _ _).trans ?_
    rw [← expect_const hS (M : ℝ)]
    exact expect_le_expect fun o _ => h o
  · simp [not_nonempty_iff_eq_empty.mp hS]

end WindowRanks
