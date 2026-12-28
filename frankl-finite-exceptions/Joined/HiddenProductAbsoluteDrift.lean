module

public import Joined.HiddenProductUniformDrift

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The uniform product-slice deletion drift bound also holds in
the mean absolute norm. -/
theorem hidden_product_absolute_deletion_drift {n m k l d e : ℕ}
    (mode : HiddenFieldMode) (hk : 0 < k) (hn : k+k ≤ n) (hd : d ≤ n)
    (ρ : ℝ) (hρ : ρ ∈ Set.Ico 0 1)
    (hFit : HiddenFieldMode.rec (motive := fun _ => Prop)
      (k ≤ d ∧ (k : ℝ)/d ≤ ρ)
      (k+d ≤ n ∧ ((k : ℝ)/(n-d : ℕ))*((d : ℝ)/(n-k : ℕ)) ≤ ρ) mode)
    (hOther : HiddenFieldMode.rec (motive := fun _ => Prop) (l ≤ e) (l+e ≤ m) mode)
    (g : Row n → Row m → ℝ) :
    let C := ((∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt ρ)^j)/k)
    let G (V : Row m) (A : Row n) := 𝔼 B ∈ hiddenPartRows mode e V, g A B
    (𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, |hiddenPartDeletionDrift mode d (G V) U|) ≤
      C*Real.sqrt (𝔼 A ∈ slice n d, 𝔼 B ∈ slice m e, (g A B)^2) := by
  intro C G
  let D (U : Row n) (V : Row m) := hiddenPartDeletionDrift mode d (G V) U
  let S := (slice n k) ×ˢ (slice m l)
  have hCS :
      (𝔼 p ∈ S, |D p.1 p.2|) ≤ Real.sqrt (𝔼 p ∈ S, (D p.1 p.2)^2) := by
    by_cases hS : S.Nonempty
    · have H := expect_mul_sq_le_sq_mul_sq S (fun p => |D p.1 p.2|) (fun _ => 1)
      simp only [mul_one,one_pow,expect_const hS,sq_abs] at H
      apply (sq_le_sq₀ (expect_nonneg (fun _ _ => abs_nonneg _)) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (expect_nonneg (fun _ _ => sq_nonneg _))]
      exact H
    · simp [not_nonempty_iff_eq_empty.mp hS]
  have h := hidden_product_deletion_drift_bound mode hk hn hd ρ hρ hFit hOther g
  change (𝔼 V ∈ slice m l, 𝔼 U ∈ slice n k, (D U V)^2) ≤
      C^2*(𝔼 A ∈ slice n d, 𝔼 B ∈ slice m e, (g A B)^2) at h
  change (𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, |D U V|) ≤ _
  rw [← expect_product _ _ (fun p => |D p.1 p.2|)]
  refine hCS.trans ?_
  dsimp only [S]
  rw [expect_product,expect_comm]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  exact (Real.sqrt_le_sqrt h).trans_eq (by rw [Real.sqrt_mul (sq_nonneg C),Real.sqrt_sq hC])

end WindowRanks
