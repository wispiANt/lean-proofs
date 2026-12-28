module

public import Joined.TrialOddTest
public import Joined.TrialRowSampleScale

@[expose] public section

open Window Window.Pairs Finset MeasureTheory ProbabilityTheory LastTools
open scoped NNReal BigOperators

namespace WindowMean

theorem gaussian_odd (σ : ℝ) (f : ℝ → ℝ) (hodd : Function.Odd f) : gaussianMean σ f = 0 := by
  haveI : (gaussianReal 0 1).IsNegInvariant :=
    ⟨by have := gaussianReal_map_neg (μ := 0) (v := 1); rwa [neg_zero] at this⟩
  have h := integral_neg_eq_self (fun z => f (σ*z)) (gaussianReal 0 1)
  have e : (fun z => f (σ*(-z))) = fun z => -f (σ*z) := by funext z; rw [mul_neg]; exact hodd _
  rw [e,integral_neg] at h
  unfold gaussianMean; linarith

theorem row_odd (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (c : α → ℝ) (d : β → ℝ)
    (_ : ∑ x, c x = 0) (_ : ∑ y, d y = 0)
    (k l m n : ℕ) (r ε P S : ℝ) (_ : 3 ≤ r) (_ : ε ≤ 1/2)
    (_ : 1 ≤ P) (_ : 1 ≤ S) (_ : S ≤ P)
    (_ : TrialSampling c k l r ε P L S B) (_ : TrialSampling d m n r ε P L S B)
    (f : ℝ → ℝ) (_ : SmoothTest f) (_ : LipschitzWith 1 f) (_ : Function.Odd f),
    |𝔼 X ∈ (univ : Finset α).powersetCard k, 𝔼 U ∈ (univ : Finset β).powersetCard m,
      f (trialPartScore c d P X U)| ≤ C*S/P^2 := by
  obtain ⟨J,hJ,h⟩ := trial_two_affine.{0,0}
  let C := J*((4*L+B)*12)+1
  refine ⟨C,by unfold C; positivity,?_⟩
  intro α β _ _ _ _ c d hc hd k l m n r ε P S hr hε₁ hP hS hSP ha hb f hf hlip ho
  obtain ⟨hx,_,_,hu⟩ := trial_row_sample_scale c hc k l r ε P L S B hr hε₁ hP hL hS hSP hB ha
  obtain ⟨hy,_,_,hw⟩ := trial_row_sample_scale d hd m n r ε P L S B hr hε₁ hP hL hS hSP hB hb
  let σ := Real.sqrt (trialAffineVar univ k c (1/P)+trialAffineVar univ m d (1/P))
  have hσ : σ^2 = _ := Real.sq_sqrt (add_nonneg hx hy)
  have hk : k ≤ (univ : Finset α).card := by rw [card_univ]; exact le_trans (Nat.le_add_right _ _) ha.1
  have hm : m ≤ (univ : Finset β).card := by rw [card_univ]; exact le_trans (Nat.le_add_right _ _) hb.1
  have H := h univ univ _ _ hk hm c d (1/P) 0 f hf hlip 0 σ (Real.sqrt_nonneg _)
  have hscore (X : Finset α) (U : Finset β) :
      0+1/P*(∑ x ∈ X, c x)+1/P*(∑ y ∈ U, d y) = trialPartScore c d P X U := by
    unfold trialPartScore
    ring
  simp only [hscore] at H
  simp only [zero_add,gaussian_odd σ f ho,sub_zero,
    labelAverage,hc,hd,zero_div,mul_zero,sub_self,abs_zero,hσ,add_zero] at H
  refine H.trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add hu hw) hJ.le).trans ?_
  unfold C
  have he : 0 ≤ S/P^2 := by positivity
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

end WindowMean
