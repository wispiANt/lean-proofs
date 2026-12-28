module

public import Joined.TrialSampledComponent

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_partner_room {α : Type*} [Fintype α]
    (c : α → ℝ) (k l : ℕ) (r ε P L S B : ℝ)
    (hr : 3 ≤ r) (hε₁ : ε ≤ 1/2) (ha : TrialSampling c k l r ε P L S B)
    (hk : 4*k ≤ Fintype.card α) (hl : 4*l ≤ Fintype.card α) :
    let n := Fintype.card α
    TrialSampling c l k r ε P L S B ∧
    2 ≤ n-k ∧ S ≤ ((n-k : ℕ) : ℝ) ∧ r / (((n-k : ℕ) : ℝ)-1) ≤ 6*B/P^2 := by
  intro n
  obtain ⟨hkl,hD,hc,h₁,h₂,hQ,hS,hB⟩ := ha
  have hn : k+l ≤ n-k := by unfold n; omega
  refine ⟨?_,hD.trans hn,hS.trans (Nat.cast_le.mpr hn),?_⟩
  · unfold TrialSampling
    dsimp only
    rw [Nat.add_comm l k]
    exact ⟨hkl,hD,hc,h₂,h₁,hQ,hS,hB⟩
  have hr' : 0 < r := by linarith
  have hf : ((k+l : ℕ) : ℝ) ≤ 3*(n/r) := by
    have he := mul_le_mul_of_nonneg_right hε₁ (show 0 ≤ (n : ℝ)/r by positivity)
    rw [Nat.cast_add]
    unfold n at *
    linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).2,he]
  have hd : 0 < ((k+l : ℕ) : ℝ)-1 := by
    have : 2 ≤ ((k+l : ℕ) : ℝ) := by exact_mod_cast hD
    linarith
  have hm : 0 < ((n-k : ℕ) : ℝ)-1 := by
    have : ((k+l : ℕ):ℝ) ≤ ((n-k : ℕ):ℝ) := Nat.cast_le.mpr hn
    linarith
  have he : (n:ℝ) ≤ 2*(((n-k : ℕ):ℝ)-1) := by
    rw [Nat.cast_sub (by unfold n; omega : k ≤ n)]
    have h : 2*k+2 ≤ n := by unfold n; omega
    have h' : 2*(k:ℝ)+2 ≤ n := by exact_mod_cast h
    linarith
  calc
    _ ≤ 6*(1/(((k+l : ℕ) : ℝ)-1)) := by
      rw [← mul_div_assoc,div_le_div_iff₀ hm hd]
      rw [← mul_div_assoc] at hf
      linarith only [(le_div_iff₀ hr').mp hf,he,hr]
    _ ≤ 6*(B/P^2) := mul_le_mul_of_nonneg_left hB (by norm_num)
    _ = _ := by ring

end Window.Pairs
