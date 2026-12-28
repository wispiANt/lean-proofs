module

public import Joined.TrialCertificateNormalization
public import Joined.TrialStoppedComparison
public import Joined.TrialSuccessTail
public import Joined.TrialSurvivalMoment

@[expose] public section

open Finset
open scoped BigOperators NNReal
namespace Window.Pairs
set_option maxHeartbeats 4000000

theorem trial_stopped_mean_and_moment {Γ Ω Δ : Type*}
    (a b : ℤ) (ha : a ≤ 0) (hb : 0 ≤ b) (upper : ℤ → ℝ≥0) (hupper : Antitone upper)
    (I J : Finset ℤ) (hI : I ⊆ Icc a b) (hJ : J ⊆ Icc a b)
    (aggregates : ℤ → Finset Γ) (orders : ℤ → Γ → Finset Ω)
    (stop : ℤ → Γ → Ω → ℤ) (g : ℤ → Γ → Ω → ℤ → Bool)
    (d : ℤ → Γ → Ω → ℤ → ℝ)
    (hstop : ∀ z ∈ Icc a b, ∀ a ∈ aggregates z, ∀ x ∈ orders z a, cutoffSupport (stop z a x) ⊆ I)
    (hg : ∀ z ∈ Icc a b, ∀ a ∈ aggregates z, ∀ x ∈ orders z a, ∀ j ∉ J,
      centeredSurvival (g z a x) j = 0)
    (drift : ℤ → ℤ → Γ → Ω → ℝ) (mask : ℤ → ℤ → Γ → Ω → Bool)
    (S A C K : ℝ) (q u : ℤ → ℝ) (hS : 1 ≤ S) (hA : 1 ≤ A) (hC : 0 ≤ C) (hK : 0 < K)
    (hq : ∀ i ∈ I, 0 ≤ q i ∧ q i ≤ 1)
    (hM : ∀ i ∈ I, q i ^ 4 * (i.natAbs : ℝ) ^ 16 ≤ A ^ 4 * S ^ 16)
    (ho : ∀ z ∈ Icc a b, ∀ a ∈ aggregates z, (orders z a).Nonempty)
    (hd : ∀ z ∈ Icc a b, ∀ i ∈ I, baseline (z-i+1) ≠ baseline z →
      (𝔼 a ∈ aggregates z, 𝔼 x ∈ orders z a, drift z i a x ^ 4) ≤ (C/K)^4)
    (hp : ∀ z ∈ Icc a b, ∀ i ∈ I, baseline (z-i+1) ≠ baseline z →
      (𝔼 a ∈ aggregates z, 𝔼 x ∈ orders z a, if mask z i a x then (1 : ℝ) else 0) ≤ q i ^ 4)
    (P B C₀ C₁ : ℝ) (hP : 0 < P) (hB : 0 ≤ B) (h₀ : 0 ≤ C₀) (h₁ : 0 ≤ C₁)
    (hu : ∀ j ∈ J, 0 ≤ u j ∧ u j ≤ 1)
    (huM : ∀ j ∈ J, u j ^ 4 * (j.natAbs : ℝ) ^ 16 ≤ A ^ 4 * S ^ 16)
    (hZ : ∀ i ∈ I, ∀ j ∈ J, i + j ∈ Icc a b)
    (hZ' : ∀ i ∈ I, ∀ j ∈ J, i + j - 1 ∈ Icc a b)
    (H : ℤ → ℤ → ℝ)
    (law : Finset Δ) (T U : Δ → ℤ) (φ : Δ → ℤ → ℝ)
    (hT : ∀ w ∈ law, cutoffSupport (T w) ⊆ I)
    (hU : ∀ w ∈ law, cutoffSupport (U w) ⊆ J)
    (truth : ℤ → Γ → Bool)
    (hagg : ∀ i ∈ Icc a b, (aggregates i).Nonempty)
    (ht : ∀ i ∈ Icc a b, (𝔼 c ∈ aggregates i, if truth i c then (1 : ℝ) else 0) ≤ upper i)
    (ε L₀ C₂ E₀ : ℝ) (hε : 0 ≤ ε) (hL : 1 ≤ L₀) (h₂ : 0 ≤ C₂)
    (hbase : (𝔼 w ∈ law, φ w 0) ≤ E₀)
    (r : ℤ → ℝ) (hrank : ∀ i ∈ Icc a b, 0 ≤ r i ∧ r i ≤ 1)
    (hrM : ∀ i ∈ Icc a b, r i ^ 4 * (i.natAbs : ℝ) ^ 16 ≤ A ^ 4 * S ^ 16) :
    let mass (z : ℤ) (c : Γ) (x : Ω) := d z c x (stop z c x)
    let pass (z : ℤ) (c : Γ) (x : Ω) := g z c x (z-stop z c x)
    let p (z : ℤ) (c : Γ) :=
      ∑ x ∈ orders z c, if pass z c x then trialMass (orders z c) (mass z c) x else 0
    let gain := ∑ z ∈ Icc a b, 𝔼 c ∈ aggregates z, p z c * (1 - p z c)
    (∀ z ∈ Icc a b, ∀ c ∈ aggregates z, ∀ x ∈ orders z c, 0 ≤ mass z c x ∧ mass z c x ≤ L₀) →
    (∀ z ∈ Icc a b, ∀ c ∈ aggregates z, ∀ x ∈ orders z c, pass z c x = true → truth z c = true) →
    (∀ c ∈ aggregates a, ∀ x ∈ orders a c, pass a c x = true) →
    (∀ z ∈ Icc a b, (𝔼 c ∈ aggregates z, (trialNormalizer (orders z c) (mass z c) - 1)^2) ≤
      (C₂ * (S/K + (ε + (1 + z.natAbs)/K)*S/P))^2) →
    (∀ z ∈ Icc a b, (𝔼 c ∈ aggregates z, 𝔼 x ∈ orders z c,
      |(if pass z c x then (1 : ℝ) else 0) - baseline z|) ≤ r z ^ 4) →
    let E (z : ℤ) (F : Γ → Ω → ℝ) := 𝔼 a ∈ aggregates z, 𝔼 x ∈ orders z a, F a x
    let F (z i : ℤ) (a : Γ) (x : Ω) := cutoffDifference (stop z a x) i
    let L (z j : ℤ) (a : Γ) (x : Ω) := centeredSurvival (g z a x) j
    let X (i : ℤ) := E i (fun a x => F i i a x * d i a x i)
    let Y (j : ℤ) := E j (fun a x => d j a x 0 * L j j a x)
    let W (z i j : ℤ) := E z (fun a x => F z i a x * (d z a x i * L z j a x))
    let V (z i j : ℤ) := E z (fun a x => F z i a x * (d z a x (i-1) * L z j a x))
    let R (z i : ℤ) := E z (fun a x => F z i a x * (d z a x i - d z a x (i-1)))
    (∀ z ∈ Icc a b, ∀ i ∈ I, baseline (z-i+1) ≠ baseline z →
      R z i = E z (fun a x => if mask z i a x then drift z i a x else 0)) →
    (∀ i ∈ I, ∀ j ∈ J, |V (i+j-1) i j - H i j| ≤
      C₀ / K * (q i ^ 2 * u j ^ 2) + C₁ / K * (q i * u j)) →
    let D (w : Δ) (i : ℤ) := φ w i - φ w (i-1)
    (∀ i ∈ I, |X i - (𝔼 w ∈ law, cutoffDifference (T w) i * D w i)| ≤
      B * (i.natAbs * q i / K)) →
    (∀ j ∈ J, |Y j - (𝔼 w ∈ law, cutoffDifference (U w) j * D w j)| ≤
      B * (j.natAbs * u j / K)) →
    (∀ i ∈ I, ∀ j ∈ J, |W (i+j) i j - H i j -
      (𝔼 w ∈ law, cutoffDifference (T w) i * cutoffDifference (U w) j *
        (D w (i+j) - D w (i+j-1)))| ≤
      B * (((i.natAbs : ℝ) + j.natAbs) * q i * u j / (K * P))) →
    ∃ μ : ℤ → ℝ,
      (∀ i ∈ Icc a b, 0 ≤ μ i) ∧ (∑ i ∈ Icc a b, μ i) = 1 ∧
      (∀ z ∈ Icc a b, (∑ i ∈ Icc z b, μ i) ≤ upper z) ∧
      (∀ h : ℝ, 0 ≤ h → h ≤ 3 →
        (∑ i ∈ Icc a b, μ i * |(i : ℝ)|^h) ≤ (192*(4*L₀*A))^(h/3)*S^h) ∧
      (𝔼 w ∈ law, φ w (T w + U w)) + gain -
        128*A*L₀*C₂*(S^2/K + ε*S^2/P + S^3/(K*P)) -
        (64*A*C*S^2/K + (C₀+C₁)*(64*A)^2*S^2/K +
          2*B*(64*A)*S^2/K + 2*B*(64*A)^2*S^3/(K*P) + E₀) ≤
        ∑ i ∈ Icc a b, (i : ℝ) * μ i := by
  intro mass pass p gain hm hcert hbot hnorm htail E F L X Y W V R hr hv D hx hy hw
  have hnonneg (z) (hz : z ∈ Icc a b) (c) (hc : c ∈ aggregates z) (x)
      (h : x ∈ orders z c) := (hm z hz c hc x h).1
  obtain ⟨μ,hμ,hunit,hmajor,hsurv,hmean⟩ := weighted_pair_certified_mean_exact
    a b ha hb upper hupper aggregates orders mass pass
    hagg ho hnonneg hbot (𝔼 w ∈ law, φ w (T w + U w))
    (128*A*L₀*C₂*(S^2/K + ε*S^2/P + S^3/(K*P)))
    (64*A*C*S^2/K + (C₀+C₁)*(64*A)^2*S^2/K +
      2*B*(64*A)*S^2/K + 2*B*(64*A)^2*S^3/(K*P) + E₀)
    (by
      intro z hz
      exact (trial_two_order_certificate (aggregates z) (orders z) (mass z) (pass z)
        (truth z) (ho z hz) (hnonneg z hz) (hcert z hz)).trans (ht z hz))
    (by
      have hn := trial_certificate_normalization (Icc a b) aggregates orders mass pass
        S A K P ε L₀ C₂ r hS hA hK hP hε hL h₂ hrank hrM ho hm hnorm
      simp only [decide_eq_true_eq] at hn
      unfold baseline at htail ⊢
      exact hn htail)
    (by
      have hs := trial_stopped_comparison (Icc a b) I J hI hJ aggregates orders stop g d
        hstop hg drift mask S A C K q u hS hA hC hK hq hM ho hd hp P B C₀ C₁ hP hB h₀ h₁
        hu huM hZ hZ' H law T U φ hT hU hr hv hx hy hw
      rw [expect_sub_distrib] at hs
      unfold mass pass
      linarith only [(abs_le.mp hs).1, hbase])
  · refine ⟨μ,hμ,hunit,hmajor,?_,hmean⟩
    have h4 : 1 ≤ 4*L₀ := by linarith
    have hA' : 1 ≤ 4*L₀*A := by nlinarith
    refine trial_survival_moment a b ha hb μ _ S (4*L₀*A) hS hA' hμ hunit hsurv ?_
    intro z hz
    have ht' := trial_success_tail (aggregates z) (orders z) (mass z) (pass z) L₀ hL
      (hagg z hz) (ho z hz) (hm z hz) z
    have hl : 0 ≤ 4*L₀ := by linarith
    refine le_trans (mul_le_mul_of_nonneg_right
      (ht'.trans (mul_le_mul_of_nonneg_left (htail z hz) hl)) (by positivity)) ?_
    rw [mul_assoc, mul_pow]
    refine (mul_le_mul_of_nonneg_left (hrM z hz) hl).trans ?_
    rw [← mul_assoc]
    have hc : 4*L₀ ≤ (4*L₀)^4 := by
      calc
        _ = 4*L₀ * 1 := by ring
        _ ≤ 4*L₀ * (4*L₀)^3 := mul_le_mul_of_nonneg_left (one_le_pow₀ h4) hl
        _ = _ := by ring
    gcongr

end Window.Pairs
