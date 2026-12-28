module

public import Joined.TrialClippedNormalizer
public import Joined.TrialCommonProfile
public import Joined.TripleSignedFourth

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_stopped_normalizer (p₁ p₂ : ℝ≥0) (N : ℝ) (hN : 0 ≤ N) (u v : ℝ × ℝ)
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (B D : Finset β) (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h)
    (f : ℤ → Finset α → Finset β → Bool) (X : TrialOrders α β → ℤ)
    (c : α → ℝ) (d : β → ℝ) (hc : ∑ x, c x = 0) (hd : ∑ y, d y = 0)
    (L : ℝ) (hL : 0 ≤ L) (hbc : ∀ x, |c x| ≤ L) (hbd : ∀ y, |d y| ≤ L)
    (P η R E : ℝ) (hP : 1 ≤ P) (hη : 0 < η) (hR : 1 ≤ R) (hE : 0 ≤ E)
    (z : ℤ) :
    let s := (A.card : ℤ)+C.card+z
    let t := (B.card : ℤ)+D.card-z
    let O := trialOrdersAt α β s t
    let W := tripleProductWeight p₁ p₂ N u v
    let split := tripleSplitWeight A C B D c d P W z
    let m := N*(1+2*(((u.1-v.1)/2)^2*(p₁:ℝ)+((u.2-v.2)/2)^2*(p₂:ℝ)))
    let Q := 40322 * Real.exp 4 * ((L^2)^2 + L^2 * L^2)
    let J := 8 * (m * (4*L)^2)^4 + 128 * (m*2)^4 * Q / η^4
    let q (i : ℤ) : ℝ := if i = 0 then 1 else min 1 (R*P^4/(i.natAbs : ℝ)^4)
    TrialReadFits A B l h s t → TrialReads A B true l h s t f X →
    (∀ i ∈ Icc l h, (η*P)^2 ≤ (((A.card : ℤ)+i).toNat : ℝ) ∧
      (η*P)^2 ≤ (((D.card : ℤ)-(z-i)).toNat : ℝ)) →
    (∀ i, (𝔼 p : TrialOrders α β, 𝔼 o ∈ O, |cutoffDifference (X (p*o)) i|) ≤ q i ^ 4) →
    (𝔼 p : TrialOrders α β, ((𝔼 o ∈ O, split p o 0) - 1)^2) ≤ E^2 →
    (𝔼 p : TrialOrders α β, (trialNormalizer O (fun o => split p o (X (p*o))) - 1)^2) ≤
      (E+64*R*(1+J)*P/P^2)^2 := by
  intro s t O W split m Q J q hfit hX hm ht hcenter
  have hp : 0 < P := by linarith
  have hJ : 0 ≤ J := by unfold J Q; positivity
  have hq := trial_common_profile P R hP hR
  refine trial_clipped_normalizer l h hl hh univ (fun _ => O) (fun p o => X (p*o)) split
    (tripleSignedDrift A C B D c d P W z) P R (P^2) (1+J) E q hP hR (by positivity)
    (by positivity) hE (fun i => (hq i).1) (fun i => (hq i).2.1)
    (fun _ _ => (trial_order_preserves _ _).1) (fun p _ o _ => (hX (p*o)).1)
    ht ?_ hcenter ?_
  · intro i hi
    have hi' : i ∈ Icc l h := Ioc_subset_Icc_self hi
    refine (triple_signed_fourth A C B D c d hc hd L P η hL hP hη hbc hbd p₁ p₂ N hN u v
      z i l h hi' (hm i hi').1 (hm i hi').2 hfit).trans ?_
    change J/P^8 ≤ ((1+J)/P^2)^4
    rw [div_pow,← pow_mul]
    exact div_le_div_of_nonneg_right ((le_add_of_nonneg_left zero_le_one : J ≤ 1+J).trans
      (le_self_pow₀ (by linarith only [hJ] : 1 ≤ 1+J) (by decide : (4 : ℕ) ≠ 0))) (by positivity)
  · exact fun i hi p _ => triple_signed_exchange A C B D l h f X c d P W z i hi p hfit hX

end Window.Pairs
