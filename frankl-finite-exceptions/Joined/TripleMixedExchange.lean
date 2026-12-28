module

public import Joined.TripleEarlierBound
public import Joined.TripleSplitDisjoint

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_mixed_exchange (p₁ p₂ : ℝ≥0) (N : ℝ) (hN : 0 ≤ N) (u₁ v₁ : ℝ × ℝ)
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (B D : Finset β) (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h)
    (f g : ℤ → Finset α → Finset β → Bool) (X Y : ℤ → TrialOrders α β → ℤ)
    (c : α → ℝ) (d : β → ℝ) (hc : ∑ x : α, c x = 0) (hd : ∑ y : β, d y = 0)
    (L : ℝ) (hL : 0 ≤ L) (hbc : ∀ x, |c x| ≤ L) (hbd : ∀ y, |d y| ≤ L)
    (P η S R : ℝ) (hP : 1 ≤ P) (hη : 0 < η) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (hf : trialCutoffAverage A B l h f (fun x => (x.natAbs : ℝ)^16) ≤ R^4*S^16)
    (hg : trialCutoffAverage C D l h g (fun x => (x.natAbs : ℝ)^16) ≤ R^4*S^16)
    (i j : ℤ) (hi : i ∈ Ioc l h) (hj : j ∈ Ioc l h) :
    let Z := 2 * (u₁.1^2 * (p₁ : ℝ) + u₁.2^2 * (p₂ : ℝ))
    let H := N*(1+Z)
    let weight := tripleProductWeight p₁ p₂ N u₁ v₁
    let s (z : ℤ) := (A.card : ℤ)+C.card+z
    let t (z : ℤ) := (B.card : ℤ)+D.card-z
    let q (k : ℤ) : ℝ := if k = 0 then 1 else min 1 (R*S^4/(k.natAbs : ℝ)^4)
    let a := ((A.card : ℤ)+i).toNat
    let b := ((C.card : ℤ)+j).toNat
    let k := ((B.card : ℤ)-i).toNat
    let m := ((D.card : ℤ)-j).toNat
    (∀ z ∈ Icc (l+l) (h+h), TrialReadFits A B l h (s z) (t z) ∧ TrialReadFits C D l h (s z) (t z)) →
    (∀ z ∈ Icc (l+l) (h+h), TrialReads A B true l h (s z) (t z) f (X z)) →
    (∀ z ∈ Icc (l+l) (h+h), TrialReads C D false l h (s z) (t z) g (Y z)) →
    0 < k → 0 < m → TrialExchangeRoom (Fintype.card α) (Fintype.card β) a b k m η P →
    let E (z r : ℤ) := 𝔼 p : TrialOrders α β, 𝔼 o ∈ trialOrdersAt α β (s z) (t z),
      cutoffDifference (X z (p*o)) i * cutoffDifference (Y z (p*o)) j *
      tripleSplitWeight A C B D c d P weight z p o r
    |E (i+j-1) (i-1) - E (i+j) i| ≤
      (8*L*H/η + 4*(N*Z)*L^2 + 800*N/η^2) / P^2 * (q i ^ 2 * q j ^ 2) +
      (10*L*H/η) / P^2 * (q i * q j) := by
  intro Z H weight s t q a b k m hfit hX hY hk hm hr E
  have hi' : i ∈ Icc l h := Ioc_subset_Icc_self hi
  have hj' : j ∈ Icc l h := Ioc_subset_Icc_self hj
  obtain ⟨_,_⟩ := mem_Ioc.mp hi
  obtain ⟨_,_⟩ := mem_Ioc.mp hj
  have h₁ : i+j-1 ∈ Icc (l+l) (h+h) := by rw [mem_Icc]; omega
  have h₂ : i+j ∈ Icc (l+l) (h+h) := by rw [mem_Icc]; omega
  have hprev := triple_earlier_bound p₁ p₂ N hN u₁ v₁ A C B D l h hl hh f g (X _) (Y _) c d hc hd
    L hL hbc hbd P η S R hP hη hS hR hf hg i j hi hj (hfit _ h₁).1 (hfit _ h₁).2
    (hX _ h₁) (hY _ h₁) hk hm hr
  have hnow := triple_split_disjoint A C B D l h f g (X _) (Y _) c d P weight i j hi' hj'
    (fun b => (if b then 1 else 0)-baseline i) (fun b => (if b then 1 else 0)-baseline j)
    (hfit _ h₂).1 (hfit _ h₂).2 (hX _ h₂) (hY _ h₂)
  refine le_trans (le_of_eq (congrArg abs (congrArg (E (i+j-1) (i-1) - ·) ?_))) hprev
  simpa only [E,cutoffDifference,decide_eq_true_eq,trialSigned] using! hnow

end Window.Pairs
