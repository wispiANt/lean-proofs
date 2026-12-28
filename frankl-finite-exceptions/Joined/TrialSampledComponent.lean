module

public import Joined.TrialContrastComponent
public import Joined.TrialUniformOrder

@[expose] public section

open LastTools
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def TrialSampling {α : Type*} [Fintype α] (c : α → ℝ) (k l : ℕ)
    (r ε P L S B : ℝ) : Prop :=
  let n := Fintype.card α
  k+l ≤ n ∧ 2 ≤ k+l ∧ (∀ x, |c x| ≤ L) ∧
  |(k:ℝ)-n/r| ≤ ε*(n/r) ∧ |(l:ℝ)-n/r| ≤ ε*(n/r) ∧
  (∑ x, c x ^ 2) ≤ r * S ^ 2 ∧ S ≤ ((k+l : ℕ) : ℝ) ∧
  1 / (((k+l : ℕ) : ℝ)-1) ≤ B / P ^ 2

theorem trial_sampled_component {α : Type*} [Fintype α] [DecidableEq α]
    (c : α → ℝ) (hc : ∑ x, c x = 0) (k l : ℕ)
    (r ε P L S B : ℝ) (hr : 3 ≤ r) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1/2)
    (hP : 1 ≤ P) (hL : 0 ≤ L) (hS : 1 ≤ S) (hSP : S ≤ P) (hB : 0 ≤ B)
    (h : TrialSampling c k l r ε P L S B) (s : ℤ) (hs : s = (k:ℤ)+l) :
    let R (π : Equiv.Perm α) := (trialFront α s).map π.toEmbedding
    let v := (2/r)*(∑ x, c x^2)/P^2
    let e := S/P^2 + ε*S/P
    let J := 72 * (12 * L ^ 2 + 80644 * Real.exp 4 * (9 + 3 * L ^ 2)) + 2 * (3 * B + 14) ^ 2
    v ≤ 2*S^2/P^2 ∧
    (𝔼 π, (trialContrastBias (R π) k c P)^2) ≤ 24*e^2 ∧
    (𝔼 π, (trialAffineVar (R π) k c (2/P) - v)^2) ≤ J*e^2 ∧
    (𝔼 π, (trialAffineLoss (R π) k c (2/P))^2) ≤ (8*L+B)^2 * (2*J+8)*e^2 := by
  intro R v e J
  obtain ⟨hkl,hD,hcL,hk,hl,hQ,hSD,hinv⟩ := h
  have hx := trialFront_size α (show 0 ≤ s by omega) (by omega)
  have he (f : Finset α → ℝ) : (𝔼 π, f (R π)) = smean univ (k+l) f := by
    unfold R
    rw [trial_permutation_slice,show (trialFront α s).card = k+l by omega]
    rfl
  obtain ⟨hv,hμ,hv',hE⟩ := trial_contrast_component univ c hc k l (by simpa using hkl)
    hD r ε P L S B hr hε hε₁ hP hL (fun x _ => hcL x) (by simpa using hk)
    (by simpa using hl) hS hSP hB hQ hSD hinv
  exact ⟨hv,(he (fun X => (trialContrastBias X k c P)^2)).le.trans hμ,
    (he (fun X => (trialAffineVar X k c (2/P)-v)^2)).le.trans hv',
    (he (fun X => (trialAffineLoss X k c (2/P))^2)).le.trans hE⟩

end Window.Pairs
