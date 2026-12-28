module

public import Joined.PartitionLinearMoments
public import Joined.PartitionLowSelection

@[expose] public section

open Finset LastStretch
open scoped BigOperators

namespace WindowCompare

theorem partition_slice_fourth {V : Finset ℕ} {k : ℕ} {η : ℝ}
    (hk : 0 < k) (hv : 2*k ≤ V.card) (f : Finset ℕ → ℝ)
    (hf₀ : ∀ A, 0 ≤ f A)
    (hb : avg V k f ≤ η)
    (hlink : ∀ x ∈ V, deg V k f x ≤ η) :
    let X := lin (coef V k f)
    avg V k (fun A => X A ^ 4) ≤
      4*((2*η)^2+3*avg V k (fun A => X A ^ 2))*avg V k (fun A => X A ^ 2) := by
  let X := lin (coef V k f)
  have hkV : (0 : ℝ) < V.card := by exact_mod_cast (show 0 < V.card by omega)
  have hv' : (2 : ℝ)*k ≤ V.card := by exact_mod_cast hv
  have hdiv₁ : 0 ≤ (1 : ℝ) - pi1 k V.card := by
    have h := (div_le_one hkV).mpr (show (k : ℝ) ≤ V.card by linarith)
    unfold pi1
    linarith
  have hdiv₂ : (1 : ℝ) - pi1 k V.card ≤ 1 := by
    unfold pi1
    exact sub_le_self _ (by positivity)
  have hdiv₃ : 1/2 ≤ (1 : ℝ) - pi1 k V.card := by
    unfold pi1
    have h := (div_le_iff₀ hkV).mpr (show (k : ℝ) ≤ (1/2)*V.card by linarith)
    linarith
  have hcoef (j : ℕ) (hj : j ∈ V) : |coef V k f j| ≤ 2*η := by
    have hb₀ := avg_nonneg (V := V) (a := k) (fun A _ _ => hf₀ A)
    have hd₀ : 0 ≤ deg V k f j := avg_nonneg fun A _ _ => hf₀ (insert j A)
    have hc₀ : 0 ≤ ((V.card : ℝ)-1)/((V.card : ℝ)-k) := by
      refine div_nonneg ?_ (by linarith)
      exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ V.card by omega))
    have hc₁ : ((V.card : ℝ)-1)/((V.card : ℝ)-k) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have he' : |deg V k f j - avg V k f| ≤ η := by rw [abs_le]; constructor <;> linarith [hlink j hj]
    rw [coef, abs_mul, abs_of_nonneg hc₀]
    exact mul_le_mul hc₁ he' (abs_nonneg _) (by norm_num)
  have hh := fourth hv hk (coef_sum hk (by omega) f) hcoef
  have h₂ : 0 ≤ avg V k (fun A => X A ^ 2) := avg_nonneg fun A _ _ => sq_nonneg _
  have h₄ : 0 ≤ avg V k (fun A => X A ^ 4) := avg_nonneg fun A _ _ => by positivity
  have he₁ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) hdiv₃ 2) h₄
  have he₂ := mul_le_mul_of_nonneg_right hdiv₂ (sq_nonneg (2*η))
  have he₃ := mul_le_mul_of_nonneg_right (add_le_add_right he₂ (3*avg V k fun A => X A ^ 2)) h₂
  change _ * avg V k (fun A => X A ^ 4) ≤ _ * avg V k (fun A => X A ^ 2) at hh
  change avg V k (fun A => X A ^ 4) ≤ _
  nlinarith only [he₁, he₃, hh]

theorem partition_low_moment_bound {V W : Finset ℕ} {k l : ℕ} {η : ℝ}
    (hk : 0 < k) (hl : 0 < l) (hv : 2*k ≤ V.card) (hw : 2*l ≤ W.card)
    (hη : 0 ≤ η) (hη' : η ≤ 1/1000) (F : Finset ℕ → Finset ℕ → ℝ)
    (hF₀ : ∀ A B, 0 ≤ F A B) (hF₁ : ∀ A B, F A B ≤ 1)
    (hb : partitionMean V W k l F ≤ 1/10000) (hb' : partitionMean V W k l F ≤ η)
    (hlink : ∀ x ∈ V, deg V k (partitionFirstMarginal W l F) x ≤ η)
    (hlink' : ∀ y ∈ W, deg W l (partitionSecondMarginal V k F) y ≤ η) :
    let L := partitionFirstOrder V W k l F
    partitionMean V W k l (fun A B => L A B ^ 4) ≤
      (1/8 : ℝ)^2 * partitionMean V W k l (fun A B => L A B ^ 2) := by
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
  have hX := partition_slice_fourth hk hv f (fun A => avg_nonneg fun B _ _ => hF₀ A B) hb' hlink
  have hY := partition_slice_fourth hl hw g (fun B => avg_nonneg fun A _ _ => hF₀ A B)
    (hgb ▸ hb') hlink'
  have hL : partitionMean V W k l (fun A B => (x A+y B)^2) = X+Y := by
    have he : (fun A B => (x A+y B)^2) = fun A B => (x A^2+y B^2)+2*(x A*y B) := by funext A B; ring
    rw [he, partitionMean_add, partitionMean_add, partitionMean_mul]
    have hxy : partitionMean V W k l (fun A B => x A*y B) = 0 := by
      simp only [partitionMean, avg_mul_left, hy, mul_zero]
      simp [avg]
    rw [hxy, mul_zero, add_zero]
    simp only [X,Y,partitionMean,avg_const (show k ≤ V.card by omega),avg_const (show l ≤ W.card by omega)]
  have hcap := (partition_linear_moments hk hl (by omega) (by omega) F hF₀ hF₁).2.2.trans hb
  change partitionMean V W k l (fun A B => (x A+y B)^2) ≤ 1/10000 at hcap
  rw [hL] at hcap
  have h4a (a b : ℝ) : (a+b)^4 ≤ 8*(a^4+b^4) := by
    nlinarith only [sq_nonneg (a-b), sq_nonneg (a^2-b^2),
      mul_nonneg (sq_nonneg (a-b)) (show 0 ≤ (a+b)^2 + 2*(a^2+b^2) by positivity)]
  change partitionMean V W k l (fun A B => (x A+y B)^4) ≤
    (1/8 : ℝ)^2 * partitionMean V W k l (fun A B => (x A+y B)^2)
  rw [hL]
  refine (partitionMean_mono (fun A B => h4a (x A) (y B))).trans ?_
  rw [partitionMean_mul, partitionMean_add]
  simp only [partitionMean,avg_const (show k ≤ V.card by omega),avg_const (show l ≤ W.card by omega)]
  change avg V k (fun A => x A^4) ≤ 4*((2*η)^2+3*X)*X at hX
  change avg W l (fun B => y B^4) ≤ 4*((2*η)^2+3*Y)*Y at hY
  have hC : 32*((2*η)^2+3*(X+Y)) ≤ (1/8 : ℝ)^2 := by
    nlinarith [pow_le_pow_left₀ hη hη' 2]
  have hQ := mul_le_mul_of_nonneg_right hC (add_nonneg hx₀ hy₀)
  nlinarith only [hX,hY,hQ,mul_nonneg hx₀ hy₀]

end WindowCompare
