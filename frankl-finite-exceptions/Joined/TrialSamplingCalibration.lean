module

public import Joined.TrialAggregateScale
public import Joined.TrialErrorRms
public import Joined.TrialPrivateBaseline

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_sampling_calibration (M L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (U V : Finset β) (hac : Disjoint A C) (huv : Disjoint U V)
    (c : α → ℝ) (d : β → ℝ) (hc : ∑ x, c x = 0) (hd : ∑ y, d y = 0)
    (r ε P S : ℝ) (hr : 3 ≤ r) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1/2)
    (hP : 1 ≤ P) (hS : 1 ≤ S) (hSP : S ≤ P)
    (F : ℝ → ℝ → ℝ) (v : ℝ≥0) (decay : ℝ), AllowedWeight F v M decay →
    ∀ z : ℤ,
    let s := (A.card : ℤ)+C.card+z
    let t := (U.card : ℤ)+V.card-z
    let e := S/P^2 + ε*S/P
    TrialReadFits A U 0 0 s t →
    TrialSampling c A.card ((C.card : ℤ)+z).toNat r ε P L S B →
    TrialSampling d U.card ((V.card : ℤ)-z).toNat r ε P L S B →
    |(2/r)*(∑ x, c x^2)/P^2 + (2/r)*(∑ y, d y^2)/P^2 - v| ≤ e →
    (𝔼 p : TrialOrders α β, ((𝔼 o ∈ trialOrdersAt α β s t,
      trialSplitWeight A C U V c d P F z p o 0)-1)^2) ≤ (C₂*e)^2 ∧
    (z = 0 → (𝔼 o, trialCentralWeight A C U V (trialPotential c d P F 0) o) ≤ 4*C₂*e*S) := by
  obtain ⟨J,hJ,hg⟩ := trial_contrast_gaussian.{0,0}
  let H := 72 * (12 * L ^ 2 + 80644 * Real.exp 4 * (9 + 3 * L ^ 2)) + 2 * (3 * B + 14) ^ 2
  let G := (8*L+B)^2 * (2*H+8)
  let C₂ := max 1 M * Real.sqrt (16*J^2*G+384+4*H+1)
  have h₂ : 0 ≤ C₂ := by unfold C₂; positivity
  refine ⟨C₂,h₂,?_⟩
  intro α β _ _ _ _ A C U V hac huv c d hc hd r ε P S hr hε hε₁ hP hS hSP
    F v decay hF z s t e hfit ha hb hδ
  have hp : 0 < P := by linarith
  have he : 0 ≤ e := by unfold e; positivity
  have hs : s = (A.card : ℤ)+((C.card : ℤ)+z).toNat := by
    have := hfit.2.1
    unfold s at *
    omega
  have ht : t = (U.card : ℤ)+((V.card : ℤ)-z).toNat := by
    have := hfit.2.2.2.2.1
    unfold t at *
    omega
  let err (p : TrialOrders α β) := trialContrastError
    ((trialFront α s).map p.1.toEmbedding) ((trialFront β t).map p.2.toEmbedding)
    A.card U.card c d P M J v
  have hmean (p : TrialOrders α β) := hg A C U V c d P z p F v M decay hF hfit
  have hbound : (𝔼 p, err p ^ 2) ≤ (C₂*e)^2 :=
    trial_error_rms c d hc hd _ _ _ _ r ε P L S B hr hε hε₁ hP hL hS hSP hB
      ha hb s t hs ht J M v hδ
  refine ⟨trial_fixed_calibration A C U V c d P hp z F v M decay hF err (C₂*e) hfit hmean hbound,?_⟩
  intro hz
  subst z
  have hx := trial_aggregate_scale c _ _ r ε P L S B hr hε₁ ha s hs
  have hy := trial_aggregate_scale d _ _ r ε P L S B hr hε₁ hb t ht
  have hroot : Real.sqrt (trialSliceVar s c + trialSliceVar t d) ≤ 4*S :=
    (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [hx.2,hy.2,sq_nonneg S]⟩)
  have hb₀ := trial_private_baseline A C U V hac huv c d hc hd P hp F v M decay hF
    err (C₂*e) (by positivity) (by simpa only [err,s,t,add_zero,sub_zero] using! hmean) hbound
  simp only [s,t,add_zero,sub_zero] at hroot
  exact (le_abs_self _).trans (hb₀.trans ((mul_le_mul_of_nonneg_left hroot
    (by positivity : 0 ≤ C₂*e)).trans_eq (by ring)))

end Window.Pairs
