module

public import Joined.BoundedRankSum

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

/-- Multiplying each of two conditional errors by a bounded cutoff
costs the bound on that cutoff times the sum of the L² errors. -/
theorem bounded_conditional_correlation {α β : Type*} (A : Finset α) (B : Finset β)
    (F G J : α → β → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hF : ∀ x ∈ A, ∀ y ∈ B, |F x y| ≤ M) :
    |𝔼 x ∈ A, 𝔼 y ∈ B, F x y*(G x y-J x y)| ≤
      M*(Real.sqrt (𝔼 x ∈ A, 𝔼 y ∈ B, (G x y)^2)+
        Real.sqrt (𝔼 x ∈ A, 𝔼 y ∈ B, (J x y)^2)) := by
  let S := A ×ˢ B
  let f (p : α × β) := F p.1 p.2
  let g (p : α × β) := G p.1 p.2
  let j (p : α × β) := J p.1 p.2
  rw [← expect_product A B (fun p => f p*(g p-j p)),
    ← expect_product A B (fun p => (g p)^2),← expect_product A B (fun p => (j p)^2)]
  change |𝔼 p ∈ S, f p*(g p-j p)| ≤ M*(Real.sqrt (𝔼 p ∈ S, (g p)^2)+
    Real.sqrt (𝔼 p ∈ S, (j p)^2))
  by_cases hS : S.Nonempty
  · have hBound (u : α × β → ℝ) : (𝔼 p ∈ S, |u p|) ≤ Real.sqrt (𝔼 p ∈ S, (u p)^2) := by
      have H := expect_mul_sq_le_sq_mul_sq S (fun p => |u p|) (fun _ => 1)
      simp only [mul_one,one_pow,expect_const hS,sq_abs] at H
      apply (sq_le_sq₀ (expect_nonneg (fun _ _ => abs_nonneg _)) (Real.sqrt_nonneg _)).mp
      rwa [Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)]
    calc
      _ ≤ 𝔼 p ∈ S, |f p*(g p-j p)| := abs_expect_le _ _
      _ ≤ 𝔼 p ∈ S, M*(|g p|+|j p|) := by
        apply expect_le_expect
        intro p hp
        have hp' := mem_product.mp hp
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right (hF p.1 hp'.1 p.2 hp'.2) (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (by
            simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (g p) (-j p)) hM)
      _ ≤ _ := by
        rw [← mul_expect,expect_add_distrib]
        exact mul_le_mul_of_nonneg_left (add_le_add (hBound g) (hBound j)) hM
  · simp [not_nonempty_iff_eq_empty.mp hS]

end WindowRanks
