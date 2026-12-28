module

public import Joined.HiddenProductUniformDrift
public import Joined.HiddenTerminalExchange

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The terminal exchange norm for a two-part field depends on the
unconditional centered hidden second moment, with the degree
contraction from the changed part. -/
theorem hidden_product_terminal_exchange_bounds {n m k l d e : ℕ}
    (mode : HiddenFieldMode) (hk : 0 < k) (hn : k+k ≤ n) (hd : d ≤ n)
    (ρ B : ℝ) (hρ : ρ ∈ Set.Ico 0 1) (hB : 0 ≤ B)
    (hFit : HiddenFieldMode.rec (motive := fun _ => Prop)
      (k ≤ d ∧ (k : ℝ)/d ≤ ρ)
      (k+d ≤ n ∧ ((k : ℝ)/(n-d : ℕ))*((d : ℝ)/(n-k : ℕ)) ≤ ρ) mode)
    (hOther : HiddenFieldMode.rec (motive := fun _ => Prop)
      (l ≤ e) (l+e ≤ m) mode)
    (g : Row n → Row m → ℝ) (hg : ∀ A B', |g A B'| ≤ B) :
    let F (V : Row m) (U : Row n) :=
      𝔼 A ∈ hiddenPartRows mode d U, 𝔼 B' ∈ hiddenPartRows mode e V, g A B'
    let C := (2*(k : ℝ)*(((n-k : ℕ) : ℝ)+1))*
      ((∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt ρ)^j)/k)
    let A := 𝔼 U ∈ slice n d, 𝔼 V ∈ slice m e, (g U V)^2
    (𝔼 V ∈ slice m l, 𝔼 U ∈ slice n k, (hiddenExchangeSum (F V) U)^2) ≤ C^2*A ∧
    (𝔼 V ∈ slice m l, 𝔼 U ∈ slice n k, (hiddenExchangeSquares (F V) U)^2) ≤ (6*B*C)^2*A := by
  intro F C A
  let G (V : Row m) (U : Row n) := 𝔼 Y ∈ hiddenPartRows mode e V, g U Y
  let L (V : Row m) := 𝔼 U ∈ slice n d, (G V U)^2
  have hL : (𝔼 V ∈ slice m l, L V) ≤ A := by
    unfold L A
    rw [expect_comm]
    apply expect_le_expect
    intro U _
    refine (expect_le_expect (fun V _ => hidden_part_expect_square_le mode V (g U))).trans_eq ?_
    exact hidden_part_uniform_marginal mode hOther (fun Y => (g U Y)^2)
  have hG (V : Row m) (U : Row n) (_ : U ∈ slice n d) : |G V U| ≤ B := by
    let T := hiddenPartRows mode e V
    by_cases hT : T.Nonempty
    · refine (abs_expect_le _ _).trans ?_
      rw [← expect_const hT B]
      exact expect_le_expect fun Y _ => hg U Y
    · change |𝔼 Y ∈ T, g U Y| ≤ B
      simp [not_nonempty_iff_eq_empty.mp hT,hB]
  have hC : 0 ≤ C := by
    unfold C
    have hSum : 0 ≤ ∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt ρ)^j :=
      tsum_nonneg fun _ => by positivity
    positivity
  have hAssoc (t : ℝ) : 2*(k : ℝ)*(((n-k : ℕ) : ℝ)+1)*
      (((∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt ρ)^j)/k)*t) = C*t := by
    unfold C
    ring
  constructor
  · have hRow (V : Row m) :
        (𝔼 U ∈ slice n k, (hiddenExchangeSum (F V) U)^2) ≤ C^2*L V := by
      have H := (hidden_terminal_exchange_bounds mode hk hn hd ρ B hρ hB hFit (G V) (hG V)).1
      rw [hAssoc] at H
      change Real.sqrt (𝔼 U ∈ slice n k, (hiddenExchangeSum (F V) U)^2) ≤ C*Real.sqrt (L V) at H
      have H' := pow_le_pow_left₀ (Real.sqrt_nonneg _) H 2
      rwa [Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _),mul_pow,
        Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)] at H'
    refine (expect_le_expect (fun V _ => hRow V)).trans ?_
    rw [← mul_expect]
    exact mul_le_mul_of_nonneg_left hL (sq_nonneg _)
  · have hRow (V : Row m) :
        (𝔼 U ∈ slice n k, (hiddenExchangeSquares (F V) U)^2) ≤ (6*B*C)^2*L V := by
      have H := (hidden_terminal_exchange_bounds mode hk hn hd ρ B hρ hB hFit (G V) (hG V)).2
      rw [hAssoc] at H
      change Real.sqrt (𝔼 U ∈ slice n k, (hiddenExchangeSquares (F V) U)^2) ≤ 6*B*(C*Real.sqrt (L V)) at H
      rw [← mul_assoc] at H
      have H' := pow_le_pow_left₀ (Real.sqrt_nonneg _) H 2
      rwa [Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _),mul_pow,
        Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)] at H'
    refine (expect_le_expect (fun V _ => hRow V)).trans ?_
    rw [← mul_expect]
    exact mul_le_mul_of_nonneg_left hL (sq_nonneg _)

end WindowRanks
