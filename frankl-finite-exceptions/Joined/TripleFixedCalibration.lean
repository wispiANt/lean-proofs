module

public import Joined.TrialAggregateMoments
public import Joined.TripleFixedLaw
public import Joined.TripleGaussianSamples
public import Joined.TripleUnitGaussian

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_fixed_calibration (L B N : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) (hN : 1 ≤ N) :
    ∃ J : ℝ, 0 < J ∧ ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (B₀ D : Finset β) (c : α → ℝ) (d : β → ℝ)
    (hc : ∑ x, c x = 0) (hd : ∑ y, d y = 0)
    (hcL : ∀ x, |c x| ≤ L) (hdL : ∀ y, |d y| ≤ L)
    (P a e τ : ℝ) (q : ℝ≥0) (H : ℝ) (hq : (q:ℝ) ≤ B)
    (hn : H = Real.sqrt (1+q*τ^2)) (hhn : H ≤ N) (z : ℤ),
    let s := (A.card : ℤ)+C.card+z
    let t := (B₀.card : ℤ)+D.card-z
    let W := tripleProductWeight q 0 H (a-1,0) (-1,0)
    TrialReadFits A B₀ 0 0 s t →
    TripleSampleScale univ univ c d s.toNat t.toNat A.card B₀.card a 1 P B e τ →
    (𝔼 p : TrialOrders α β,
      ((𝔼 o ∈ trialOrdersAt α β s t, tripleSplitWeight A C B₀ D c d P W z p o 0) - 1)^2) ≤
      (J*e)^2 := by
  obtain ⟨J,hJ,h⟩ := triple_gaussian_samples L B N hL hB hN
  refine ⟨J,hJ,?_⟩
  intro α β _ _ _ _ A C B₀ D c d hc hd hcL hdL P a e τ q H hq hn hhn z s t W hfit hs
  have ht : 0 ≤ τ := by
    unfold TripleSampleScale at hs
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ht,_⟩ := hs
    exact ht
  have hmain := h univ univ c d hc hd (fun x _ => hcL x) (fun y _ => hdL y)
    _ _ _ _ _ _ _ _ _ hs q 0 H (1,0) (-1,0) (by rw [hn]; positivity) hhn (by simpa using hq)
  simp only [triple_unit_gaussian q H τ ht hn] at hmain
  have hs₁ : (trialFront α s).card = s.toNat := by
    obtain ⟨_,h₁,h₂,_⟩ := hfit
    have := trialFront_size α (show 0 ≤ s by omega) h₂
    omega
  have ht₁ : (trialFront β t).card = t.toNat := by
    obtain ⟨_,_,_,_,h₁,h₂⟩ := hfit
    have := trialFront_size β (show 0 ≤ t by omega) h₂
    omega
  let F (X : Finset α) (U : Finset β) :=
    ((𝔼 Y ∈ X.powersetCard A.card, 𝔼 V ∈ U.powersetCard B₀.card,
      tripleProductWeight q 0 H (1,0) (-1,0) (a*trialPartScore c d P Y V) (trialPartScore c d P X U))-1)^2
  have ex := trial_permutation_slice (trialFront α s) (fun X =>
    𝔼 U ∈ (univ : Finset β).powersetCard t.toNat, F X U)
  have eu (X) := trial_permutation_slice (trialFront β t) (F X)
  rw [hs₁] at ex
  rw [ht₁] at eu
  rw [← univ_product_univ,expect_product]
  refine le_trans (le_of_eq ?_) hmain
  refine Eq.trans ?_ ex
  refine expect_congr rfl fun π _ => Eq.trans ?_ (eu _)
  refine expect_congr rfl fun σ _ => ?_
  unfold W
  rw [triple_fixed_law A C B₀ D c d P z (π,σ) q H a hfit]

end Window.Pairs
