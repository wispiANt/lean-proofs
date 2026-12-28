module

public import Joined.TrialBlockLaw

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def trialFront (γ : Type*) [Fintype γ] (k : ℤ) : Finset γ :=
  trialPrefix γ k.toNat

noncomputable def trialBack (γ : Type*) [Fintype γ] [DecidableEq γ] (t m : ℤ) : Finset γ :=
  trialFront γ t \ trialFront γ (t-m)

theorem trialFront_mono {γ : Type*} [Fintype γ] {k j : ℤ} (h : k ≤ j) :
    trialFront γ k ⊆ trialFront γ j := by
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hx).2 (Int.toNat_le_toNat h)⟩

theorem trialBack_mono {γ : Type*} [Fintype γ] [DecidableEq γ] {t k j : ℤ} (h : k ≤ j) :
    trialBack γ t k ⊆ trialBack γ t j := by
  intro x hx
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun he => (mem_sdiff.mp hx).2
    (trialFront_mono (sub_le_sub_left h t) he)⟩

theorem trialFront_size (γ : Type*) [Fintype γ] {k : ℤ} (hk : 0 ≤ k)
    (ht : k ≤ Fintype.card γ) : ((trialFront γ k).card : ℤ) = k := by
  unfold trialFront
  rw [trialPrefix_card _ _ (by omega)]
  omega

theorem trial_front_back (γ : Type*) [Fintype γ] [DecidableEq γ] (t k m : ℤ)
    (hk : 0 ≤ k) (hkt : k ≤ t) (hm : 0 ≤ m) (hmt : m ≤ t)
    (ht : t ≤ Fintype.card γ) :
    ((trialFront γ k).card : ℤ) = k ∧ ((trialBack γ t m).card : ℤ) = m ∧
    (k+m ≤ t → Disjoint (trialFront γ k) (trialBack γ t m)) ∧
    (k+m = t → trialFront γ k ∪ trialBack γ t m = trialFront γ t) := by
  have hs : trialFront γ (t-m) ⊆ trialFront γ t := trialFront_mono (by omega)
  refine ⟨trialFront_size _ hk (hkt.trans ht),?_,?_,?_⟩
  · unfold trialBack
    rw [card_sdiff_of_subset hs]
    have h₁ := trialFront_size γ (hk.trans hkt) ht
    have h₂ := trialFront_size γ (show 0 ≤ t-m by omega) (by omega)
    omega
  · intro h
    exact disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hy).2
      (trialFront_mono (show k ≤ t-m by omega) hx)
  · intro h
    rw [show k = t-m by omega]
    exact union_sdiff_of_subset hs

end Window.Pairs
