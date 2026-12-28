module

public import Joined.TrialDerivativeTest
public import Joined.TrialFixedContrastLaw
public import Joined.TrialGaussianDerivative
public import Joined.TrialTwoAffine

@[expose] public section

open MeasureTheory ProbabilityTheory
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def trialContrastBias {α : Type*} (S : Finset α) (k : ℕ) (c : α → ℝ) (P : ℝ) :=
  ((↑(2 : ℕ) : ℝ)/P)*k*labelAverage S c - (∑ x ∈ S, c x)/P

noncomputable def trialContrastError {α β : Type*}
    (S : Finset α) (T : Finset β) (k l : ℕ) (c : α → ℝ) (d : β → ℝ)
    (P M C : ℝ) (v : ℝ≥0) :=
  max 1 M * (C * (trialAffineLoss S k c ((↑(2 : ℕ) : ℝ)/P) + trialAffineLoss T l d ((↑(2 : ℕ) : ℝ)/P)) +
    |trialContrastBias S k c P + trialContrastBias T l d P| +
    |trialAffineVar S k c ((↑(2 : ℕ) : ℝ)/P) + trialAffineVar T l d ((↑(2 : ℕ) : ℝ)/P) - v|/(↑(2 : ℕ) : ℝ))

theorem trial_contrast_gaussian :
    ∃ J : ℝ, 0 < J ∧ ∀ {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (c : α → ℝ) (d : β → ℝ) (P : ℝ) (z : ℤ) (p : TrialOrders α β)
    (F : ℝ → ℝ → ℝ) (v : ℝ≥0) (M decay : ℝ), AllowedWeight F v M decay →
    let s := (A.card : ℤ)+C.card+z
    let t := (B.card : ℤ)+D.card-z
    let R := (trialFront α s).map p.1.toEmbedding
    let T := (trialFront β t).map p.2.toEmbedding
    TrialReadFits A B 0 0 s t → ∀ w,
      |(𝔼 o ∈ trialOrdersAt α β s t,
        deriv (F (trialFixedContrast A C B D c d P z p o)) w) - 1| ≤
      trialContrastError R T A.card B.card c d P M J v := by
  obtain ⟨J,hJ,h⟩ := trial_two_affine
  refine ⟨J,hJ,?_⟩
  intro α β _ _ _ _ A C B D c d P z p F v M decay hF s t R T hfit w
  have hs : (A.card : ℤ) ≤ s := by simpa using hfit.2.1
  have ht : (B.card : ℤ) ≤ t := by simpa using hfit.2.2.2.2.1
  have ha : A.card ≤ R.card := by
    unfold R
    rw [card_map]
    have := trialFront_size α (show 0 ≤ s by omega) hfit.2.2.1
    omega
  have hb : B.card ≤ T.card := by
    unfold T
    rw [card_map]
    have := trialFront_size β (show 0 ≤ t by omega) hfit.2.2.2.2.2
    omega
  let K := max 1 M
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let G (x : ℝ) := deriv (F x) w
  let f (x : ℝ) := G x / K
  obtain ⟨hf,hl⟩ := trial_derivative_test F v M decay hF w
  have hg : gaussianMean (Real.sqrt v) (fun x => f (0+x)) = 1/K := by
    have he : (∫ x, G x ∂gaussianReal 0 v) = 1 := trial_gaussian_derivative F v M decay hF w
    have hcont : Continuous G := hF.2.2.2.2.1.continuous.comp
      (show Continuous (fun x : ℝ => (x,w)) by fun_prop)
    rw [WindowCompare.gaussian_integral_scaled v hcont] at he
    simp only [gaussianMean,f,zero_add,integral_div]
    exact congrArg (fun x => x/K) he
  let ρ := -trialPartScore c d P R T
  have hu := h R T _ _ ha hb c d (2/P) ρ f hf hl 0 (Real.sqrt v) (Real.sqrt_nonneg _)
  dsimp only at hu
  have hm : ρ + 2/P*A.card*labelAverage R c + 2/P*B.card*labelAverage T d =
      trialContrastBias R A.card c P + trialContrastBias T B.card d P := by
    unfold ρ trialPartScore trialContrastBias
    norm_num
    ring
  rw [hg,Real.sq_sqrt v.coe_nonneg,sub_zero,hm] at hu
  rw [trial_fixed_contrast_law A C B D c d P z p G hfit]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hu hk.le)
  have ea (x : ℝ) : max 1 M * |x| = |K*x| := by rw [abs_mul,abs_of_pos hk]
  rw [ea,mul_sub,mul_div_cancel₀ _ hk.ne']
  congr 2
  rw [mul_expect]
  refine expect_congr rfl fun X _ => ?_
  rw [mul_expect]
  refine expect_congr rfl fun Y _ => ?_
  unfold f
  rw [mul_div_cancel₀ _ hk.ne']
  congr 1
  unfold ρ trialPartScore
  ring

end Window.Pairs
