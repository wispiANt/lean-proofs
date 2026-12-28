module

public import Joined.HiddenExchangeAggregate
public import Joined.HiddenPartUniformDrift

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The exchange square estimate written on the uniform slice rather
than on the type of slice points. -/
theorem slice_exchange_expectation_bound {n k : ℕ} (g : Row n → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hg : ∀ X ∈ slice n k, |g X| ≤ B) :
    Real.sqrt (𝔼 X ∈ slice n k, (hiddenExchangeSquares g X)^2) ≤
      6*B*Real.sqrt (𝔼 X ∈ slice n k, (hiddenExchangeSum g X)^2) := by
  let G (X : SlicePoint n k) := g X.val
  have H := slice_exchange_gamma_norm_bound G B hB (fun X => hg X.val X.property)
  have hSquare (X : SlicePoint n k) :
      exchangeGamma sliceTranspositions G X = hiddenExchangeSquares g X.val := rfl
  have hSum (X : SlicePoint n k) :
      exchangeLaplacian sliceTranspositions G X = -hiddenExchangeSum g X.val := by
    unfold exchangeLaplacian hiddenExchangeSum
    rw [← sum_neg_distrib]
    exact sum_congr rfl (fun p _ => by
      change g X.val-g (X.val.map (Equiv.swap p.val.1 p.val.2).toEmbedding) =
        -(g (X.val.map (Equiv.swap p.val.1 p.val.2).toEmbedding)-g X.val)
      ring)
  simp only [hSquare,hSum,neg_sq] at H
  change Real.sqrt (∑ X : (slice n k), (hiddenExchangeSquares g X.val)^2) ≤
    6*B*Real.sqrt (∑ X : (slice n k), (hiddenExchangeSum g X.val)^2) at H
  have e₁ := (slice n k).sum_coe_sort (fun X => (hiddenExchangeSquares g X)^2)
  have e₂ := (slice n k).sum_coe_sort (fun X => (hiddenExchangeSum g X)^2)
  rw [e₁,e₂] at H
  simp only [expect_eq_sum_div_card,Real.sqrt_div (sum_nonneg (fun _ _ => sq_nonneg _)),
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right H (Real.sqrt_nonneg _)

/-- Terminal exchange-sum and exchange-square norms, in units of the
uniform deletion drift. This uses the exact ordered-pair normalization. -/
theorem hidden_terminal_exchange_bounds {n k d : ℕ} (mode : HiddenFieldMode)
    (hk : 0 < k) (hn : k+k ≤ n) (hd : d ≤ n)
    (ρ B : ℝ) (hρ : ρ ∈ Set.Ico 0 1) (hB : 0 ≤ B)
    (hFit : HiddenFieldMode.rec (motive := fun _ => Prop)
      (k ≤ d ∧ (k : ℝ)/d ≤ ρ)
      (k+d ≤ n ∧ ((k : ℝ)/(n-d : ℕ))*((d : ℝ)/(n-k : ℕ)) ≤ ρ) mode)
    (g : Row n → ℝ) (hg : ∀ A ∈ slice n d, |g A| ≤ B) :
    let F (X : Row n) := 𝔼 A ∈ hiddenPartRows mode d X, g A
    let C := 2*(k : ℝ)*(((n-k : ℕ) : ℝ)+1)*
      (((∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt ρ)^j)/k)*
        Real.sqrt (𝔼 A ∈ slice n d, (g A)^2))
    Real.sqrt (𝔼 X ∈ slice n k, (hiddenExchangeSum F X)^2) ≤ C ∧
    Real.sqrt (𝔼 X ∈ slice n k, (hiddenExchangeSquares F X)^2) ≤ 6*B*C := by
  intro F C
  let D := 2*(k : ℝ)*(((n-k : ℕ) : ℝ)+1)
  have hD : 0 < D := by dsimp [D]; positivity
  have hEq (X : Row n) (hX : X ∈ slice n k) :
      hiddenExchangeSum F X = D*hiddenPartDeletionDrift mode d g X := by
    have hk' := (mem_powersetCard.mp hX).2
    have H := field_deletion_laplacian F X
    change hiddenPartDeletionDrift mode d g X =
      -(∑ p : DistinctLabelPair n, (F X-F (X.map (Equiv.swap p.val.1 p.val.2).toEmbedding))) /
      (2*(X.card : ℝ)*((Xᶜ.card : ℝ)+1)) at H
    rw [card_compl,Fintype.card_fin,hk',← sum_neg_distrib] at H
    simp only [neg_sub] at H
    change _ = hiddenExchangeSum F X / D at H
    rw [H,mul_div_cancel₀ _ hD.ne']
  have hG (X : Row n) (hX : X ∈ slice n k) : |F X| ≤ B := by
    let S := hiddenPartRows mode d X
    have hA (A : Row n) (hA : A ∈ S) : A ∈ slice n d := by
      cases mode <;> simp only [S,hiddenPartRows,mem_filter] at hA <;> exact hA.1
    by_cases hS : S.Nonempty
    · change |𝔼 A ∈ S, g A| ≤ B
      rw [abs_le]
      exact ⟨(expect_const hS (-B)).symm.le.trans (expect_le_expect (fun A hA' =>
          (abs_le.mp (hg A (hA A hA'))).1)),
        (expect_le_expect (fun A hA' => (abs_le.mp (hg A (hA A hA'))).2)).trans_eq
          (expect_const hS B)⟩
    · change |𝔼 A ∈ S, g A| ≤ B
      rw [not_nonempty_iff_eq_empty.mp hS,expect_empty,abs_zero]
      exact hB
  have hDrift := hidden_part_uniform_deletion_drift mode hk hn hd ρ hρ hFit g
  have hFirst : Real.sqrt (𝔼 X ∈ slice n k, (hiddenExchangeSum F X)^2) ≤ C := by
    rw [expect_congr rfl (fun X hX => congrArg (fun t : ℝ => t^2) (hEq X hX))]
    simp only [mul_pow,← mul_expect,Real.sqrt_mul (sq_nonneg D),Real.sqrt_sq hD.le]
    exact mul_le_mul_of_nonneg_left hDrift hD.le
  exact ⟨hFirst,(slice_exchange_expectation_bound F B hB hG).trans
    (mul_le_mul_of_nonneg_left hFirst (by positivity))⟩

end WindowRanks
