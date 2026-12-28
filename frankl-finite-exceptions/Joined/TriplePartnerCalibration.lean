module

public import Joined.TripleGaussianSamples

@[expose] public section

open LastTools
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

private theorem uniform_complement_mean {α : Type*} [DecidableEq α]
    (M : Finset α) (b : ℕ) (hb : b ≤ M.card) (F : Finset α → ℝ) :
    smean M b (fun X => F (M \ X)) = smean M (M.card - b) F := by
  apply expect_bij' (fun X _ => M \ X) (fun Y _ => M \ Y)
  · intro X hX
    obtain ⟨hXM, hcard⟩ := mem_powersetCard.mp hX
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hXM, hcard]⟩
  · intro Y hY
    obtain ⟨hYM, hcard⟩ := mem_powersetCard.mp hY
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hYM, hcard]; omega⟩
  · intro X hX
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hX).1
  · intro Y hY
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hY).1
  · intro X _
    rfl

theorem triple_partner_calibration (L B N : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) (hN : 1 ≤ N) :
    ∃ J : ℝ, 0 < J ∧ ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (B₀ D : Finset β) (c : α → ℝ) (d : β → ℝ)
    (hc : ∑ x, c x = 0) (hd : ∑ y, d y = 0)
    (hcL : ∀ x, |c x| ≤ L) (hdL : ∀ y, |d y| ≤ L)
    (P b e τ : ℝ) (p h : ℝ≥0) (H : ℝ) (u v : ℝ × ℝ)
    (hq : p*v.1^2 + h*v.2^2 ≤ B) (hh : 0 ≤ H) (hhn : H ≤ N),
    let x := trialPartScore c d P
    let W := tripleProductWeight p h H u v
    TripleSampleScale univ univ c d (Fintype.card α-A.card) (Fintype.card β-B₀.card)
      C.card D.card 1 b P B e τ →
    (𝔼 X ∈ (univ : Finset α).powersetCard A.card, 𝔼 U ∈ (univ : Finset β).powersetCard B₀.card,
      ((𝔼 Y ∈ (univ \ X).powersetCard C.card, 𝔼 V ∈ (univ \ U).powersetCard D.card, W (x X U) (x Y V)) -
        gaussianMean τ (fun z => W (x X U) (-b*x X U+z)))^2) ≤ (J*e)^2 := by
  obtain ⟨J,hJ,hmain⟩ := triple_gaussian_samples L B N hL hB hN
  refine ⟨J,hJ,?_⟩
  intro α β _ _ _ _ A C B₀ D c d hc hd hcL hdL P b e τ p h H u v hq hh hhn x W hs
  have he := hmain univ univ c d hc hd (fun x _ => hcL x) (fun y _ => hdL y)
    _ _ _ _ _ _ _ _ _ hs p h H v (-u) hh hhn hq
  let G (X : Finset α) (U : Finset β) :=
    ((𝔼 Y ∈ X.powersetCard C.card, 𝔼 V ∈ U.powersetCard D.card,
        tripleProductWeight p h H v (-u) (1*x Y V) (x X U)) -
      gaussianMean τ (fun z => tripleProductWeight p h H v (-u) (b*x X U+z) (x X U)))^2
  have hx := uniform_complement_mean univ A.card (card_le_card (subset_univ A))
    (fun X => smean univ (Fintype.card β-B₀.card) (G X))
  have hu (X) := uniform_complement_mean univ B₀.card (card_le_card (subset_univ B₀)) (G X)
  rw [card_univ] at hx hu
  refine le_trans (le_of_eq ?_) he
  refine Eq.trans ?_ hx
  refine expect_congr rfl fun X _ => Eq.trans ?_ (hu _)
  refine expect_congr rfl fun U _ => ?_
  have hm : x (univ \ X) (univ \ U) = -x X U := by
    unfold x trialPartScore
    rw [sum_sdiff_eq_sub (subset_univ X),sum_sdiff_eq_sub (subset_univ U),hc,hd]
    ring
  have hw (y : ℝ) : tripleProductWeight p h H v (-u) y (-x X U) = W (x X U) y := by
    simp only [W,tripleProductWeight,Prod.fst_neg,Prod.snd_neg,neg_mul_neg,add_comm]
  simp only [G,hm,one_mul,mul_neg,neg_mul,hw]

end Window.Pairs
