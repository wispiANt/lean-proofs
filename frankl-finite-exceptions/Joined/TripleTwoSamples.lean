module

public import Joined.TrialComponentsL2
public import Joined.TrialFixedSum
public import Joined.TripleAffineScale
public import Joined.TripleMeanScale

@[expose] public section

open LastTools
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 3500000

theorem triple_two_samples (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
    (M : Finset α) (T : Finset β) (c : α → ℝ) (d : β → ℝ)
    (hc : ∑ x ∈ M, c x = 0) (hd : ∑ y ∈ T, d y = 0)
    (hcL : ∀ x ∈ M, |c x| ≤ L) (hdL : ∀ y ∈ T, |d y| ≤ L)
    (D E k l : ℕ) (hk : k ≤ D) (hl : l ≤ E)
    (hD : 2 ≤ D) (hE : 2 ≤ E) (hM : D ≤ M.card) (hT : E ≤ T.card)
    (a b P e : ℝ) (ha : |a| ≤ 2) (hP : 1 ≤ P) (hPD : P ≤ D) (hPE : P ≤ E)
    (he : (1+B)/P ≤ e)
    (hu : tripleNominal M D k c a P ≤ B) (hv : tripleNominal T E l d a P ≤ B)
    (hx : tripleBiasCost M D k c a b P ≤ 24*e^2) (hy : tripleBiasCost T E l d a b P ≤ 24*e^2)
    (f : Finset α → Finset β → ℝ → ℝ) (hf : ∀ X U, SmoothTest (f X U))
    (hlip : ∀ X U, LipschitzWith 1 (f X U)) (τ : ℝ) (hτ : 0 ≤ τ),
    |tripleNominal M D k c a P + tripleNominal T E l d a P - τ^2| ≤ e →
    (𝔼 X ∈ M.powersetCard D, 𝔼 U ∈ T.powersetCard E,
      ((𝔼 Y ∈ X.powersetCard k, 𝔼 V ∈ U.powersetCard l, f X U (a*trialPartScore c d P Y V)) -
        gaussianMean τ (fun z => f X U (b*trialPartScore c d P X U+z)))^2) ≤ (C*e)^2 := by
  obtain ⟨J,hJ,h⟩ := trial_two_affine.{0,0}
  let H := 32*B*L^2 + 80644*Real.exp 4*(B^2+8*B*L^2)
  let G := (8*L+1)^2*(2*H+8)
  let C := Real.sqrt (16*J^2*G+384+4*H+1)
  have hH : 0 ≤ H := by unfold H; positivity
  have hG : 0 ≤ G := by unfold G; positivity
  have hh : 0 < 16*J^2*G+384+4*H+1 := by positivity
  refine ⟨C,Real.sqrt_pos.mpr hh,?_⟩
  intro α β _ _ M T c d hc hd hcL hdL D E k l hk hl hD hE hM hT a b P e ha hP hPD hPE
    he hu hv hx hy f hf hlip τ hτ hδ
  have hp : 0 < P := by linarith
  let u := tripleNominal M D k c a P
  let v := tripleNominal T E l d a P
  obtain ⟨_,_,_,hu',hA⟩ := triple_affine_scale M c hc D k hk hD hM a P L B ha hP hPD hL hcL hu
  obtain ⟨_,_,_,hv',hB'⟩ := triple_affine_scale T d hd E l hl hE hT a P L B ha hP hPE hL hdL hv
  have hvar : H/P^2 ≤ H*e^2 := by
    have hz : 1/P ≤ e := le_trans (by gcongr; linarith) he
    rw [show H/P^2 = H*(1/P)^2 by ring]
    gcongr
  have hloss : G*((1+B)/P)^2 ≤ G*e^2 := by gcongr
  let I := M.powersetCard D
  let O := T.powersetCard E
  have hI := powersetCard_nonempty.mpr hM
  have hO := powersetCard_nonempty.mpr hT
  let x (X : Finset α) := a/P*k*labelAverage X c-b*((∑ i ∈ X, c i)/P)
  let y (U : Finset β) := a/P*l*labelAverage U d-b*((∑ i ∈ U, d i)/P)
  have hx' := (triple_mean_scale M c hc D k hM a b P).le.trans hx
  have hy' := (triple_mean_scale T d hd E l hT a b P).le.trans hy
  have ht := trial_components_L2 (I ×ˢ O) (hI.product hO)
    (fun p => trialAffineLoss p.1 k c (a/P)) (fun p => trialAffineLoss p.2 l d (a/P))
    (fun p => x p.1) (fun p => y p.2)
    (fun p => trialAffineVar p.1 k c (a/P)-u) (fun p => trialAffineVar p.2 l d (a/P)-v)
    1 J H G e (u+v-τ^2) zero_le_one
    (by rw [expect_product]; simpa only [O,expect_const hO] using! hA.trans hloss)
    (by rw [expect_product]; simpa only [I,expect_const hI] using! hB'.trans hloss)
    (by rw [expect_product]; simpa only [O,expect_const hO] using! hx')
    (by rw [expect_product]; simpa only [I,expect_const hI] using! hy')
    (by rw [expect_product]; simpa only [O,expect_const hO] using! hu'.trans hvar)
    (by rw [expect_product]; simpa only [I,expect_const hI] using! hv'.trans hvar)
    hδ
  rw [expect_product,one_pow,one_mul] at ht
  unfold C
  rw [mul_pow,Real.sq_sqrt hh.le]
  refine le_trans (expect_le_expect fun X hX => expect_le_expect fun U hU => ?_) ht
  have hs := h X U k l (by rw [(mem_powersetCard.mp hX).2]; exact hk)
    (by rw [(mem_powersetCard.mp hU).2]; exact hl) c d (a/P) 0 (f X U) (hf X U) (hlip X U)
    (b*trialPartScore c d P X U) τ hτ
  dsimp only at hs ⊢
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  have hscore (Y : Finset α) (V : Finset β) :
      0+a/P*(∑ y ∈ Y, c y)+a/P*(∑ y ∈ V, d y) = a*trialPartScore c d P Y V := by
    unfold trialPartScore
    ring
  have hμ : 0+a/P*k*labelAverage X c+a/P*l*labelAverage U d -
      b*trialPartScore c d P X U = x X+y U := by
    unfold x y trialPartScore
    ring
  simp only [hscore,hμ] at hs
  rw [one_mul,show trialAffineVar X k c (a/P)-u+
    (trialAffineVar U l d (a/P)-v)+(u+v-τ^2) =
    trialAffineVar X k c (a/P)+trialAffineVar U l d (a/P)-τ^2 by ring]
  exact hs

end Window.Pairs
