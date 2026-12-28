module

public import Joined.TrialComponentsL2
public import Joined.TrialPartnerComponent
public import Joined.TrialPartnerRoom

@[expose] public section

open LastTools
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 3500000

theorem trial_partner_gaussian (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (c : α → ℝ) (d : β → ℝ) (hc : ∑ x, c x = 0) (hd : ∑ y, d y = 0)
    (k l m n : ℕ) (r ε P S : ℝ) (hr : 3 ≤ r) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1/2)
    (hP : 1 ≤ P) (hS : 1 ≤ S) (hSP : S ≤ P)
    (ha : TrialSampling c k l r ε P L S B) (hb : TrialSampling d m n r ε P L S B)
    (hk : 4*k ≤ Fintype.card α) (hl : 4*l ≤ Fintype.card α)
    (hm : 4*m ≤ Fintype.card β) (hn : 4*n ≤ Fintype.card β)
    (f : Finset α → Finset β → ℝ → ℝ) (hf : ∀ X U, SmoothTest (f X U))
    (hlip : ∀ X U, LipschitzWith 1 (f X U)) (τ : ℝ) (hτ : 0 ≤ τ),
    let a := 1/(r-1)
    let e := S/P^2 + ε*S/P
    |((1-a)/r)*(∑ x, c x^2)/P^2 + ((1-a)/r)*(∑ y, d y^2)/P^2 - τ^2| ≤ e →
    (𝔼 X ∈ (univ : Finset α).powersetCard k, 𝔼 U ∈ (univ : Finset β).powersetCard m,
      ((𝔼 Y ∈ (univ \ X).powersetCard l, 𝔼 V ∈ (univ \ U).powersetCard n,
        f X U (trialPartScore c d P Y V)) -
        gaussianMean τ (fun t => f X U (-a*trialPartScore c d P X U + t)))^2) ≤
      (C*e)^2 := by
  obtain ⟨J,hJ,h⟩ := trial_two_affine.{0,0}
  let H := 72 * (12 * L ^ 2 + 80644 * Real.exp 4 * (9 + 3 * L ^ 2)) + 2 * (3 * (6*B) + 14) ^ 2
  let G := (4*L+6*B)^2 * (2*H+8)
  let C := Real.sqrt (16*J^2*G+384+4*H+1)
  have hh : 0 < 16*J^2*G+384+4*H+1 := by unfold G H; positivity
  refine ⟨C,Real.sqrt_pos.mpr hh,?_⟩
  intro α β _ _ _ _ c d hc hd k l m n r ε P S hr hε hε₁ hP hS hSP ha hb hk hl hm hn
    f hf hlip τ hτ a e hδ
  obtain ⟨_,hD,hSD,hi⟩ := trial_partner_room c k l r ε P L S B hr hε₁ ha hk hl
  obtain ⟨_,hD',hSD',hi'⟩ := trial_partner_room d m n r ε P L S B hr hε₁ hb hm hn
  obtain ⟨hkl,_,hbc,hk',hl',hQ,_⟩ := ha
  obtain ⟨hmn,_,hbd,hm',hn',hQ',_⟩ := hb
  obtain ⟨hx,hu,hA⟩ := trial_partner_component univ c hc k l (by simpa using hkl)
    (by simpa using hD) r ε P L S (6*B) hr hε hε₁ hP hL (fun x _ => hbc x)
    (by simpa using hk') (by simpa using hl') hS hSP (by positivity) hQ (by simpa using hSD)
    (by simpa using hi)
  obtain ⟨hy,hv,hB'⟩ := trial_partner_component univ d hd m n (by simpa using hmn)
    (by simpa using hD') r ε P L S (6*B) hr hε hε₁ hP hL (fun x _ => hbd x)
    (by simpa using hm') (by simpa using hn') hS hSP (by positivity) hQ' (by simpa using hSD')
    (by simpa using hi')
  let I := (univ : Finset α).powersetCard k
  let O := (univ : Finset β).powersetCard m
  have hI : I.Nonempty := powersetCard_nonempty.mpr (by rw [card_univ]; omega)
  have hO : O.Nonempty := powersetCard_nonempty.mpr (by rw [card_univ]; omega)
  let u := ((1-a)/r)*(∑ x, c x^2)/P^2
  let v := ((1-a)/r)*(∑ y, d y^2)/P^2
  have ht := trial_components_L2 (I ×ˢ O) (hI.product hO)
    (fun p => trialAffineLoss (univ \ p.1) l c (1/P)) (fun p => trialAffineLoss (univ \ p.2) n d (1/P))
    (fun p => trialPartnerBias univ p.1 l c r P) (fun p => trialPartnerBias univ p.2 n d r P)
    (fun p => trialAffineVar (univ \ p.1) l c (1/P)-u) (fun p => trialAffineVar (univ \ p.2) n d (1/P)-v)
    1 J H G e (u+v-τ^2) zero_le_one
    (by rw [expect_product]; simpa only [expect_const hO] using! hA)
    (by rw [expect_product]; simpa only [expect_const hI] using! hB')
    (by rw [expect_product]; simpa only [expect_const hO] using! hx)
    (by rw [expect_product]; simpa only [expect_const hI] using! hy)
    (by rw [expect_product]; simpa only [expect_const hO] using! hu)
    (by rw [expect_product]; simpa only [expect_const hI] using! hv)
    hδ
  rw [expect_product,one_pow,one_mul] at ht
  unfold C
  rw [mul_pow,Real.sq_sqrt hh.le]
  refine le_trans (expect_le_expect fun X hX => expect_le_expect fun U hU => ?_) ht
  have h₁ : l ≤ (univ \ X).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,(mem_powersetCard.mp hX).2]
    omega
  have h₂ : n ≤ (univ \ U).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,(mem_powersetCard.mp hU).2]
    omega
  have hs := h _ _ l n h₁ h₂ c d (1/P) 0 (f X U) (hf X U) (hlip X U)
    (-a*trialPartScore c d P X U) τ hτ
  dsimp only at hs ⊢
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  have hscore (Y : Finset α) (V : Finset β) :
      0+1/P*(∑ y ∈ Y, c y)+1/P*(∑ y ∈ V, d y) = trialPartScore c d P Y V := by
    unfold trialPartScore
    ring
  have hμ : 0+1/P*l*labelAverage (univ \ X) c+1/P*n*labelAverage (univ \ U) d -
      -a*trialPartScore c d P X U =
      trialPartnerBias univ X l c r P + trialPartnerBias univ U n d r P := by
    unfold trialPartnerBias trialPartScore a
    ring
  simp only [hscore,hμ] at hs
  rw [one_mul,show trialAffineVar (univ \ X) l c (1/P)-u+
    (trialAffineVar (univ \ U) n d (1/P)-v)+(u+v-τ^2) =
    trialAffineVar (univ \ X) l c (1/P)+trialAffineVar (univ \ U) n d (1/P)-τ^2 by ring]
  exact hs

end Window.Pairs
