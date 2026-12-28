module

public import Joined.TrialComponentsL2
public import Joined.TrialSampledComponent

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_error_rms {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (c : α → ℝ) (d : β → ℝ)
    (hc : ∑ x, c x = 0) (hd : ∑ y, d y = 0) (k l m n : ℕ)
    (r ε P L S B : ℝ) (hr : 3 ≤ r) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1/2)
    (hP : 1 ≤ P) (hL : 0 ≤ L) (hS : 1 ≤ S) (hSP : S ≤ P) (hB : 0 ≤ B)
    (ha : TrialSampling c k l r ε P L S B) (hb : TrialSampling d m n r ε P L S B)
    (s t : ℤ) (hs : s = (k:ℤ)+l) (ht : t = (m:ℤ)+n)
    (J M : ℝ) (v : ℝ≥0) :
    let R (π : Equiv.Perm α) := (trialFront α s).map π.toEmbedding
    let T (π : Equiv.Perm β) := (trialFront β t).map π.toEmbedding
    let e := S/P^2 + ε*S/P
    let H := 72 * (12 * L ^ 2 + 80644 * Real.exp 4 * (9 + 3 * L ^ 2)) + 2 * (3 * B + 14) ^ 2
    let G := (8*L+B)^2 * (2*H+8)
    let C := max 1 M * Real.sqrt (16*J^2*G+384+4*H+1)
    |(2/r)*(∑ x, c x^2)/P^2 + (2/r)*(∑ y, d y^2)/P^2 - v| ≤ e →
    (𝔼 p : TrialOrders α β, trialContrastError (R p.1) (T p.2) k m c d P M J v ^ 2) ≤
      (C*e)^2 := by
  intro R T e H G C hδ
  let u := (2/r)*(∑ x, c x^2)/P^2
  let w := (2/r)*(∑ y, d y^2)/P^2
  obtain ⟨_,hx,hu,ha'⟩ := trial_sampled_component c hc k l r ε P L S B hr hε hε₁ hP hL
    hS hSP hB ha s hs
  obtain ⟨_,hy,hw,hb'⟩ := trial_sampled_component d hd m n r ε P L S B hr hε hε₁ hP hL
    hS hSP hB hb t ht
  have hh := trial_components_L2 (univ : Finset (TrialOrders α β)) univ_nonempty
    (fun p => trialAffineLoss (R p.1) k c (2/P)) (fun p => trialAffineLoss (T p.2) m d (2/P))
    (fun p => trialContrastBias (R p.1) k c P) (fun p => trialContrastBias (T p.2) m d P)
    (fun p => trialAffineVar (R p.1) k c (2/P) - u) (fun p => trialAffineVar (T p.2) m d (2/P) - w)
    (max 1 M) J H G e (u+w-v) (le_max_of_le_left zero_le_one)
    (by rw [← univ_product_univ,expect_product]; simpa only [expect_const univ_nonempty] using! ha')
    (by rw [← univ_product_univ,expect_product]; simpa only [expect_const univ_nonempty] using! hb')
    (by rw [← univ_product_univ,expect_product]; simpa only [expect_const univ_nonempty] using! hx)
    (by rw [← univ_product_univ,expect_product]; simpa only [expect_const univ_nonempty] using! hy)
    (by rw [← univ_product_univ,expect_product]; simpa only [expect_const univ_nonempty] using! hu)
    (by rw [← univ_product_univ,expect_product]; simpa only [expect_const univ_nonempty] using! hw)
    hδ
  have hn : 0 ≤ 16*J^2*G+384+4*H+1 := by unfold G H; positivity
  unfold C
  rw [mul_pow,mul_pow,Real.sq_sqrt hn]
  refine le_trans (le_of_eq ?_) hh
  refine expect_congr rfl fun p _ => ?_
  rw [show trialAffineVar (R p.1) k c (2/P)-u+(trialAffineVar (T p.2) m d (2/P)-w)+
    (u+w-v) = trialAffineVar (R p.1) k c (2/P)+trialAffineVar (T p.2) m d (2/P)-v by ring]
  rfl

end Window.Pairs
