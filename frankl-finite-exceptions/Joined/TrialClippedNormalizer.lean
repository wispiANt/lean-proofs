module

public import Joined.TrialOrderLaw
public import Joined.TrialSplitDrift
public import Joined.TrialSuccessTail

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem deviation_indicator (i X : ℤ) :
    (if decide (i ≤ X) != decide (i ≤ 0) then (1 : ℝ) else 0) =
      |cutoffDifference X i| := by
  by_cases h : i ≤ X <;> by_cases g : i ≤ 0 <;> norm_num [cutoffDifference, baseline, h, g]

theorem trial_clipped_normalizer {Γ Ω : Type*}
    (a b : ℤ) (ha : a ≤ 0) (hb : 0 ≤ b)
    (G : Finset Γ) (O : Γ → Finset Ω) (X : Γ → Ω → ℤ)
    (d : Γ → Ω → ℤ → ℝ) (drift : ℤ → Γ → Ω → ℝ)
    (S A K C E : ℝ) (q : ℤ → ℝ)
    (hS : 1 ≤ S) (hA : 1 ≤ A) (hK : 0 < K) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hM : ∀ i : ℤ, q i ^ 4 * (i.natAbs : ℝ)^16 ≤ A^4*S^16)
    (ho : ∀ c ∈ G, (O c).Nonempty)
    (hx : ∀ c ∈ G, ∀ w ∈ O c, X c w ∈ Icc a b)
    (ht : ∀ i, (𝔼 c ∈ G, 𝔼 w ∈ O c, |cutoffDifference (X c w) i|) ≤ q i ^ 4)
    (hd : ∀ i ∈ Ioc a b, (𝔼 c ∈ G, 𝔼 w ∈ O c, drift i c w ^ 4) ≤ (C/K)^4)
    (hc : (𝔼 c ∈ G, ((𝔼 w ∈ O c, d c w 0)-1)^2) ≤ E^2) :
    let mask (i : ℤ) (c : Γ) (w : Ω) := decide (i ≤ X c w) != decide (i ≤ 0)
    (∀ i ∈ Ioc a b, ∀ c ∈ G,
      (𝔼 w ∈ O c, cutoffDifference (X c w) i * (d c w i - d c w (i-1))) =
      (𝔼 w ∈ O c, if mask i c w then drift i c w else 0)) →
    (𝔼 c ∈ G, (trialNormalizer (O c) (fun w => d c w (X c w)) - 1)^2) ≤
      (E + 64*A*C*S/K)^2 := by
  intro mask hr
  refine trial_split_normalizer_L2 G (Ioc a b) (fun _ => O) drift mask
    (fun c => trialNormalizer (O c) (fun w => d c w (X c w)))
    (fun c => (𝔼 w ∈ O c, d c w 0)-1) C E S A K q hC hE hS hA hK
    (fun _ _ => ho) (fun i _ => hq i) (fun i _ => hM i) hc hd ?_ ?_
  · intro i _
    simpa only [mask, deviation_indicator] using ht i
  · intro c h
    let f (i : ℤ) (c : Γ) := 𝔼 w ∈ O c, if mask i c w then drift i c w else 0
    have hh : (𝔼 w ∈ O c, d c w (X c w)) - (𝔼 w ∈ O c, d c w 0) =
        ∑ i ∈ Ioc a b, f i c := by
      rw [← expect_sub_distrib]
      calc
        _ = 𝔼 w ∈ O c, ∑ i ∈ Ioc a b,
            cutoffDifference (X c w) i * (d c w i - d c w (i-1)) := by
          refine expect_congr rfl fun w hw => ?_
          exact trial_window_weight_telescope a b _ ha hb (mem_Icc.mp (hx c h w hw)).1
            (mem_Icc.mp (hx c h w hw)).2 (d c w)
        _ = _ := by
          rw [expect_sum_comm]
          exact sum_congr rfl fun i hi => hr i hi c h
    change trialNormalizer (O c) (fun w => d c w (X c w)) - 1 =
      ((𝔼 w ∈ O c, d c w 0)-1) + ∑ i ∈ Ioc a b, f i c
    rw [← hh, expect_eq_sum_div_card (O c) (fun w => d c w (X c w))]
    unfold trialNormalizer
    ring

end Window.Pairs
