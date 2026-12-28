module

public import Joined.BoundaryDeletionRemainder

@[expose] public section

open Finset WindowCompare LastStretch
open scoped BigOperators

namespace WindowRanks

set_option maxHeartbeats 750000 in
theorem deletion_linear_fourth {V W : Finset ℕ} {k l : ℕ} {s Δ : ℝ}
    (hs : 2 ≤ s) (hk : 0 < k) (hl : 0 < l)
    (hV : s*k ≤ (V.card : ℝ)-k-1) (hW : s*l ≤ (W.card : ℝ)-l-1)
    (hΔ : 0 ≤ Δ) (hΔ₁ : Δ ≤ 1) (F : Finset ℕ → Finset ℕ → ℝ)
    (hF₀ : ∀ A B, 0 ≤ F A B) (hF₁ : ∀ A B, F A B ≤ 1)
    (hb : partitionMean V W k l F ≤ Δ)
    (hlink : ∀ x ∈ V, deg V k (partitionFirstMarginal W l F) x ≤ Δ)
    (hlink' : ∀ y ∈ W, deg W l (partitionSecondMarginal V k F) y ≤ Δ) :
    s^4*partitionMean V W k l (fun A B => deletionLinear V W k l F A B ^ 4) ≤
      224*Δ*partitionMean V W k l F := by
  have hv : 2*k ≤ V.card := by
    have H := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) k)
    exact_mod_cast (show (2 : ℝ)*k ≤ V.card by linarith only [H,hV])
  have hw : 2*l ≤ W.card := by
    have H := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) l)
    exact_mod_cast (show (2 : ℝ)*l ≤ W.card by linarith only [H,hW])
  let f := partitionFirstMarginal W l F
  let g := partitionSecondMarginal V k F
  let x := lin (coef V k f)
  let y := lin (coef W l g)
  let X := avg V k (fun A => x A ^ 2)
  let Y := avg W l (fun B => y B ^ 2)
  have hx₀ : 0 ≤ X := avg_nonneg fun A _ _ => sq_nonneg _
  have hy₀ : 0 ≤ Y := avg_nonneg fun B _ _ => sq_nonneg _
  have hx : avg V k x = 0 := avg_lin (by omega) (coef_sum hk (by omega) f)
  have hy : avg W l y = 0 := avg_lin (by omega) (coef_sum hl (by omega) g)
  have hgb : avg W l g = partitionMean V W k l F := (partition_average_commute V W k l F).symm
  have hX := partition_slice_fourth hk hv f (fun A => avg_nonneg fun B _ _ => hF₀ A B) hb hlink
  have hY := partition_slice_fourth hl hw g (fun B => avg_nonneg fun A _ _ => hF₀ A B)
    (hgb ▸ hb) hlink'
  have hL : partitionMean V W k l (fun A B => (x A+y B)^2) = X+Y := by
    have he : (fun A B => (x A+y B)^2) = fun A B => (x A^2+y B^2)+2*(x A*y B) := by funext A B; ring
    rw [he, partitionMean_add, partitionMean_add, partitionMean_mul]
    have hxy : partitionMean V W k l (fun A B => x A*y B) = 0 := by
      simp only [partitionMean, avg_mul_left, hy, mul_zero]
      simp [avg]
    rw [hxy, mul_zero, add_zero]
    simp only [X,Y,partitionMean,avg_const (show k ≤ V.card by omega),avg_const (show l ≤ W.card by omega)]
  have hcap := (partition_linear_moments (V := V) (W := W) hk hl (by omega) (by omega) F hF₀ hF₁).2.2
  change partitionMean V W k l (fun A B => (x A+y B)^2) ≤ _ at hcap
  rw [hL] at hcap
  have h4a (a b : ℝ) : (a+b)^4 ≤ 8*(a^4+b^4) := by
    nlinarith only [sq_nonneg (a-b),sq_nonneg (a^2-b^2),
      mul_nonneg (sq_nonneg (a-b)) (show 0 ≤ (a+b)^2+2*(a^2+b^2) by positivity)]
  let q₁ : ℝ := s*(k : ℝ)/(V.card-k : ℕ)
  let q₂ : ℝ := s*(l : ℝ)/(W.card-l : ℕ)
  have hq₁ : q₁ ≤ 1 := by
    have hpos : (0 : ℝ) < (V.card-k : ℕ) := by exact_mod_cast (show 0 < V.card-k by omega)
    dsimp [q₁]
    apply (div_le_one hpos).mpr
    rw [Nat.cast_sub (by omega : k ≤ V.card)]
    linarith only [hV]
  have hq₂ : q₂ ≤ 1 := by
    have hpos : (0 : ℝ) < (W.card-l : ℕ) := by exact_mod_cast (show 0 < W.card-l by omega)
    dsimp [q₂]
    apply (div_le_one hpos).mpr
    rw [Nat.cast_sub (by omega : l ≤ W.card)]
    linarith only [hW]
  have hs₀ : 0 ≤ s := by linarith only [hs]
  have hq₁₀ : 0 ≤ q₁ := by dsimp [q₁]; positivity
  have hq₂₀ : 0 ≤ q₂ := by dsimp [q₂]; positivity
  have hpoint (A B : Finset ℕ) :
      s^4*deletionLinear V W k l F A B ^ 4 ≤ 8*(x A^4+y B^4) := by
    have hE : s*deletionLinear V W k l F A B = q₁*x A+q₂*y B := by
      dsimp [deletionLinear,q₁,q₂,x,y]
      ring
    rw [← mul_pow,hE]
    refine (h4a _ _).trans ?_
    rw [mul_pow,mul_pow]
    have h₁ := pow_le_pow_left₀ hq₁₀ hq₁ 4
    have h₂ := pow_le_pow_left₀ hq₂₀ hq₂ 4
    have h₃ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ x A^4 by positivity)
    have h₄ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ y B^4 by positivity)
    nlinarith only [h₃,h₄]
  rw [← partitionMean_mul]
  refine (partitionMean_mono hpoint).trans ?_
  rw [partitionMean_mul,partitionMean_add]
  simp only [partitionMean,avg_const (show l ≤ W.card by omega),avg_const (show k ≤ V.card by omega)]
  change avg V k (fun A => x A^4) ≤ 4*((2*Δ)^2+3*X)*X at hX
  change avg W l (fun B => y B^4) ≤ 4*((2*Δ)^2+3*Y)*Y at hY
  have hCx : (2*Δ)^2+3*X ≤ 7*Δ := by
    nlinarith only [mul_nonneg hΔ (sub_nonneg.mpr hΔ₁),hcap,hb,hy₀]
  have hCy : (2*Δ)^2+3*Y ≤ 7*Δ := by
    nlinarith only [mul_nonneg hΔ (sub_nonneg.mpr hΔ₁),hcap,hb,hx₀]
  have h₁ := mul_le_mul_of_nonneg_right hCx hx₀
  have h₂ := mul_le_mul_of_nonneg_right hCy hy₀
  have h₃ := mul_le_mul_of_nonneg_left hcap hΔ
  unfold partitionMean at h₃
  nlinarith only [h₁,h₂,h₃,hX,hY]

end WindowRanks
