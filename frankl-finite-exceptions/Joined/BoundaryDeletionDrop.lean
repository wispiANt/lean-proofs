module

public import Joined.BoundaryDeletionFourth

@[expose] public section

open Finset LastStretch WindowCompare
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- A product-slice version of the low-link deletion estimate. The
populations need only lower bounds relative to their row sizes. -/
theorem small_product_drop {V W : Finset ℕ} {k l : ℕ} {s Δ : ℝ}
    (hs : 2 ≤ s) (hk : 0 < k) (hl : 0 < l)
    (hV : s*k ≤ (V.card : ℝ)-k-1) (hW : s*l ≤ (W.card : ℝ)-l-1)
    (hΔ : 0 < Δ) (hΔ₁ : Δ ≤ 1) (F : Finset ℕ → Finset ℕ → ℝ)
    (hF₀ : ∀ A B, 0 ≤ F A B) (hF₁ : ∀ A B, F A B ≤ 1)
    (hb : partitionMean V W k l F ≤ Δ)
    (hlink : ∀ x ∈ V, deg V k (partitionFirstMarginal W l F) x ≤ Δ)
    (hlink' : ∀ y ∈ W, deg W l (partitionSecondMarginal V k F) y ≤ Δ) :
    let μ := partitionMean V W k l F
    partitionMean V W k l (fun A B => if partitionMean (V \ A) (W \ B) k l F <
      μ - 32*Real.sqrt (Real.sqrt Δ)/s - 64/s^2 then 1 else 0) ≤ μ/8 := by
  classical
  intro μ
  let L := deletionLinear V W k l F
  let E := deletionLinearRemainder V W k l F
  let a := 32*Real.sqrt (Real.sqrt Δ)/s
  let b := 64/s^2
  have hs₀ : 0 < s := by linarith only [hs]
  have ha : 0 < a := by dsimp [a]; positivity
  have hb₀ : 0 < b := by dsimp [b]; positivity
  have hμ : 0 ≤ μ := partitionMean_nonneg hF₀
  have hL := deletion_linear_fourth hs hk hl hV hW hΔ.le hΔ₁ F hF₀ hF₁ hb hlink hlink'
  have hE := deletion_linear_remainder_bound hV hW hs hk hl F hF₀ hF₁
  have hPoint (A B : Finset ℕ) :
      (if partitionMean (V \ A) (W \ B) k l F < μ-a-b then (1 : ℝ) else 0) ≤
        L A B ^ 4/a^4 + E A B ^ 2/b^2 := by
    by_cases H : partitionMean (V \ A) (W \ B) k l F < μ-a-b
    · rw [if_pos H]
      have hEq : partitionMean (V \ A) (W \ B) k l F = μ - L A B + E A B := by
        dsimp [μ,L,E,deletionLinearRemainder]
        ring
      rw [hEq] at H
      by_cases h₁ : a < L A B
      · have hh : a^4 ≤ L A B ^ 4 := pow_le_pow_left₀ ha.le h₁.le 4
        have hq : (1 : ℝ) ≤ L A B ^ 4/a^4 := (le_div_iff₀ (by positivity)).mpr (by simpa using hh)
        linarith only [hq,show 0 ≤ E A B ^ 2/b^2 by positivity]
      · have h₂ : b < -E A B := by linarith only [H,le_of_not_gt h₁]
        have hh : b^2 ≤ E A B ^ 2 := by
          calc
            _ ≤ (-E A B)^2 := pow_le_pow_left₀ hb₀.le h₂.le 2
            _ = _ := by ring
        have hq : (1 : ℝ) ≤ E A B ^ 2/b^2 := (le_div_iff₀ (by positivity)).mpr (by simpa using hh)
        linarith only [hq,show 0 ≤ L A B ^ 4/a^4 by positivity]
    · rw [if_neg H]
      positivity
  change partitionMean V W k l (fun A B => if partitionMean (V \ A) (W \ B) k l F <
    μ-a-b then 1 else 0) ≤ _
  refine (partitionMean_mono hPoint).trans ?_
  have haPow : a^4 = 32^4*Δ/s^4 := by
    have hx : (Real.sqrt (Real.sqrt Δ))^4 = Δ := by
      rw [show (Real.sqrt (Real.sqrt Δ))^4 = ((Real.sqrt (Real.sqrt Δ))^2)^2 by ring,
        Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hΔ.le]
    dsimp [a]
    rw [div_pow,mul_pow,hx]
  have hbPow : b^2 = 64^2/s^4 := by dsimp [b]; ring
  have hL' : partitionMean V W k l (fun A B => L A B ^ 4)/a^4 ≤ μ/16 := by
    rw [haPow,div_div_eq_mul_div]
    apply (div_le_iff₀ (show 0 < (32 : ℝ)^4*Δ by positivity)).mpr
    change s^4 * partitionMean V W k l (fun A B => L A B ^ 4) ≤ _
      at hL
    rw [mul_comm _ (s^4)]
    nlinarith only [hL,mul_nonneg hΔ.le hμ]
  have hE' : partitionMean V W k l (fun A B => E A B ^ 2)/b^2 ≤ μ/16 := by
    rw [hbPow,div_div_eq_mul_div]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 64^2)).mpr
    change s^4 * partitionMean V W k l (fun A B => E A B ^ 2) ≤ 54*μ at hE
    rw [mul_comm _ (s^4)]
    linarith only [hE,hμ]
  rw [partitionMean_add]
  simp_rw [div_eq_mul_inv _ (a^4),mul_comm _ ((a^4)⁻¹), partitionMean_mul,
    div_eq_mul_inv _ (b^2),mul_comm _ ((b^2)⁻¹), partitionMean_mul]
  rw [div_eq_mul_inv,mul_comm _ ((a^4)⁻¹)] at hL'
  rw [div_eq_mul_inv,mul_comm _ ((b^2)⁻¹)] at hE'
  linarith only [hL',hE']

end WindowRanks
