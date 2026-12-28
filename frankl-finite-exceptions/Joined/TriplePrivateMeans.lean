module

public import Joined.TrialSignedMarginal
public import Joined.TripleSizedSwap

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_private_means (p₁ p₂ : ℝ≥0) (N : ℝ) (u v : ℝ × ℝ)
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (B D : Finset β) (hac : Disjoint A C) (hbd : Disjoint B D)
    (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h) (f g : ℤ → Finset α → Finset β → Bool)
    (c : α → ℝ) (d : β → ℝ) (P : ℝ) (T U : TrialPairOrders A C B D → ℤ)
    (ht : ∀ o, T o ∈ Icc l h) (hu : ∀ o, U o ∈ Icc l h) :
    let x := trialPartScore c d P
    let W := fun X Y R V => tripleProductWeight p₁ p₂ N u v (x X R) (x Y V)
    let w := trialCentralWeight A C B D W
    (∀ i ∈ Icc l h, (𝔼 o, cutoffDifference (T o) i * w o) =
      trialCentral A C B D (trialPrior f i) (fun _ _ => 1) W) →
    (∀ i ∈ Icc l h, (𝔼 o, cutoffDifference (U o) i * w o) =
      trialCentral A C B D (fun _ _ => 1) (trialPrior g i) W) →
    let row (I J : Finset α) (K L : Finset β) (b : ℤ → Finset α → Finset β → Bool) (r s : ℝ × ℝ) :=
      𝔼 X ∈ (univ : Finset α).powersetCard I.card, 𝔼 R ∈ (univ : Finset β).powersetCard K.card,
        trialConditionalCutoff l h b (fun i => (i : ℝ)) X R *
          (𝔼 Y ∈ (univ \ X).powersetCard J.card, 𝔼 V ∈ (univ \ R).powersetCard L.card,
            tripleProductWeight p₁ p₂ N r s (x X R) (x Y V))
    (𝔼 o, (↑(T o + U o) : ℝ) * w o) = row A C B D f u v + row C A D B g v u := by
  intro x W w h₁ h₂ row
  let W' := fun X Y R V => tripleProductWeight p₁ p₂ N v u (x X R) (x Y V)
  have h₂' (i) (hi : i ∈ Icc l h) := (h₂ i hi).trans
    (triple_sized_swap p₁ p₂ N u v A.card C.card B.card D.card (fun _ _ => 1) (trialPrior g i) c d P)
  have r₁ := trial_signed_marginal A C B D l h hl hh f T w (fun _ => 0) (fun _ _ => 0) W ht
    (by simp [trialCentral,LastTools.smean]) h₁
  have r₂ := trial_signed_marginal C A D B l h hl hh g U w (fun _ => 0) (fun _ _ => 0) W' hu
    (by simp [trialCentral,LastTools.smean]) h₂'
  simp only [sub_zero] at r₁ r₂
  simp only [Int.cast_add,add_mul,expect_add_distrib]
  exact congrArg₂ (· + ·) r₁ r₂

end Window.Pairs
