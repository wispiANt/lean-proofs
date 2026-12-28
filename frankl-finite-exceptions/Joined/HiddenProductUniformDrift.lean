module

public import Joined.HiddenFieldTower
public import Joined.HiddenPartUniformDrift

@[expose] public section

open Finset Window Last.Lev
open scoped BigOperators

namespace WindowRanks

theorem hidden_part_uniform_marginal {n k d : ℕ} (mode : HiddenFieldMode)
    (hFit : HiddenFieldMode.rec (motive := fun _ => Prop) (k ≤ d) (k+d ≤ n) mode)
    (g : Row n → ℝ) :
    (𝔼 X ∈ slice n k, 𝔼 A ∈ hiddenPartRows mode d X, g A) =
      𝔼 A ∈ slice n d, g A := by
  classical
  cases mode
  · have h (X : Row n) : hiddenPartRows .contains d X = (slice n d).filter (X ⊆ ·) := by
      ext Y
      simp only [hiddenPartRows,mem_filter]
    simp only [h]
    exact containing_field_tower_finite (univ : Row n) k d hFit g
  · have h (X : Row n) : hiddenPartRows .avoids d X = (slice n d).filter (Disjoint X) := by
      ext Y
      simp only [hiddenPartRows,mem_filter]
    simp only [h]
    exact avoiding_field_tower_finite (univ : Row n) k d (by simpa using hFit) g

theorem hidden_part_expect_square_le {n d : ℕ} (mode : HiddenFieldMode) (X : Row n)
    (g : Row n → ℝ) :
    (𝔼 A ∈ hiddenPartRows mode d X, g A)^2 ≤
      𝔼 A ∈ hiddenPartRows mode d X, (g A)^2 := by
  let S := hiddenPartRows mode d X
  by_cases hS : S.Nonempty
  · have H := expect_mul_sq_le_sq_mul_sq S g (fun _ => 1)
    simpa only [mul_one,one_pow,expect_const hS] using H
  · have he : S = ∅ := not_nonempty_iff_eq_empty.mp hS
    simp only [show hiddenPartRows mode d X = ∅ from he,expect_empty,zero_pow (by norm_num : (2 : ℕ) ≠ 0),le_refl]

/-- Averaging the other part of a product hidden field does not enlarge
the squared deletion-drift bound on the part being changed. -/
theorem hidden_product_deletion_drift_bound {n m k l d e : ℕ} (mode : HiddenFieldMode)
    (hk : 0 < k) (hn : k+k ≤ n) (hd : d ≤ n)
    (ρ : ℝ) (hρ : ρ ∈ Set.Ico 0 1)
    (hFit : HiddenFieldMode.rec (motive := fun _ => Prop)
      (k ≤ d ∧ (k : ℝ)/d ≤ ρ)
      (k+d ≤ n ∧ ((k : ℝ)/(n-d : ℕ))*((d : ℝ)/(n-k : ℕ)) ≤ ρ) mode)
    (hOther : HiddenFieldMode.rec (motive := fun _ => Prop) (l ≤ e) (l+e ≤ m) mode)
    (g : Row n → Row m → ℝ) :
    let C := ((∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt ρ)^j)/k)
    let G (V : Row m) (A : Row n) := 𝔼 B ∈ hiddenPartRows mode e V, g A B
    (𝔼 V ∈ slice m l, 𝔼 U ∈ slice n k,
      (hiddenPartDeletionDrift mode d (G V) U)^2) ≤
      C^2*(𝔼 A ∈ slice n d, 𝔼 B ∈ slice m e, (g A B)^2) := by
  intro C G
  have hSq (V : Row m) :
      (𝔼 U ∈ slice n k, (hiddenPartDeletionDrift mode d (G V) U)^2) ≤
      C^2*(𝔼 A ∈ slice n d, (G V A)^2) := by
    have H := hidden_part_uniform_deletion_drift mode hk hn hd ρ hρ hFit (G V)
    change Real.sqrt (𝔼 U ∈ slice n k, (hiddenPartDeletionDrift mode d (G V) U)^2) ≤
      C*Real.sqrt (𝔼 A ∈ slice n d, (G V A)^2) at H
    have hLeft : 0 ≤ (𝔼 U ∈ slice n k, (hiddenPartDeletionDrift mode d (G V) U)^2) :=
      expect_nonneg fun _ _ => sq_nonneg _
    have hRight : 0 ≤ (𝔼 A ∈ slice n d, (G V A)^2) := expect_nonneg fun _ _ => sq_nonneg _
    have hBound := pow_le_pow_left₀ (Real.sqrt_nonneg _) H 2
    rwa [Real.sq_sqrt hLeft,mul_pow,Real.sq_sqrt hRight] at hBound
  refine (expect_le_expect (fun V _ => hSq V)).trans ?_
  rw [← mul_expect,expect_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply expect_le_expect
  intro A _
  have H (V : Row m) : (G V A)^2 ≤ 𝔼 B ∈ hiddenPartRows mode e V, (g A B)^2 :=
    hidden_part_expect_square_le mode V (g A)
  exact (expect_le_expect (fun V _ => H V)).trans_eq (hidden_part_uniform_marginal mode hOther _)

end WindowRanks
