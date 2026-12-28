module

public import Joined.TrialStoppedComparison

@[expose] public section

open Finset
open scoped BigOperators
namespace Window.Pairs
set_option maxHeartbeats 2000000

theorem triple_stopped_merger {Γ Ω Δ : Type*}
    (Z I J : Finset ℤ) (hI : I ⊆ Z) (hJ : J ⊆ Z)
    (aggregates : ℤ → Finset Γ) (orders : ℤ → Γ → Finset Ω)
    (stop : ℤ → Γ → Ω → ℤ) (g : ℤ → Γ → Ω → ℤ → Bool)
    (d : ℤ → Γ → Ω → ℤ → ℝ)
    (hstop : ∀ z ∈ Z, ∀ a ∈ aggregates z, ∀ x ∈ orders z a, cutoffSupport (stop z a x) ⊆ I)
    (hg : ∀ z ∈ Z, ∀ a ∈ aggregates z, ∀ x ∈ orders z a, ∀ j ∉ J,
      centeredSurvival (g z a x) j = 0)
    (drift : ℤ → ℤ → Γ → Ω → ℝ) (mask : ℤ → ℤ → Γ → Ω → Bool)
    (S A C K : ℝ) (q u : ℤ → ℝ) (hS : 1 ≤ S) (hA : 1 ≤ A) (hC : 0 ≤ C) (hK : 0 < K)
    (hq : ∀ i ∈ I, 0 ≤ q i ∧ q i ≤ 1)
    (hM : ∀ i ∈ I, q i ^ 4 * (i.natAbs : ℝ) ^ 16 ≤ A ^ 4 * S ^ 16)
    (ho : ∀ z ∈ Z, ∀ a ∈ aggregates z, (orders z a).Nonempty)
    (hd : ∀ z ∈ Z, ∀ i ∈ I, baseline (z-i+1) ≠ baseline z →
      (𝔼 a ∈ aggregates z, 𝔼 x ∈ orders z a, drift z i a x ^ 4) ≤ (C/K)^4)
    (hp : ∀ z ∈ Z, ∀ i ∈ I, baseline (z-i+1) ≠ baseline z →
      (𝔼 a ∈ aggregates z, 𝔼 x ∈ orders z a, if mask z i a x then (1 : ℝ) else 0) ≤ q i ^ 4)
    (P B C₀ C₁ : ℝ) (hP : 0 < P) (hB : 0 ≤ B) (h₀ : 0 ≤ C₀) (h₁ : 0 ≤ C₁)
    (hu : ∀ j ∈ J, 0 ≤ u j ∧ u j ≤ 1)
    (huM : ∀ j ∈ J, u j ^ 4 * (j.natAbs : ℝ) ^ 16 ≤ A ^ 4 * S ^ 16)
    (hZ : ∀ i ∈ I, ∀ j ∈ J, i + j ∈ Z)
    (hZ' : ∀ i ∈ I, ∀ j ∈ J, i + j - 1 ∈ Z)
    (law : Finset Δ) (T U : Δ → ℤ) (central : Δ → ℝ)
    (hT : ∀ w ∈ law, cutoffSupport (T w) ⊆ I)
    (hU : ∀ w ∈ law, cutoffSupport (U w) ⊆ J) :
    let E (z : ℤ) (F : Γ → Ω → ℝ) := 𝔼 a ∈ aggregates z, 𝔼 x ∈ orders z a, F a x
    let F (z i : ℤ) (a : Γ) (x : Ω) := cutoffDifference (stop z a x) i
    let L (z j : ℤ) (a : Γ) (x : Ω) := centeredSurvival (g z a x) j
    let X (i : ℤ) := E i (fun a x => F i i a x * d i a x i)
    let Y (j : ℤ) := E j (fun a x => d j a x 0 * L j j a x)
    let W (z i j : ℤ) := E z (fun a x => F z i a x * (d z a x i * L z j a x))
    let V (z i j : ℤ) := E z (fun a x => F z i a x * (d z a x (i-1) * L z j a x))
    let R (z i : ℤ) := E z (fun a x => F z i a x * (d z a x i - d z a x (i-1)))
    (∀ z ∈ Z, ∀ i ∈ I, baseline (z-i+1) ≠ baseline z →
      R z i = E z (fun a x => if mask z i a x then drift z i a x else 0)) →
    (∀ i ∈ I, ∀ j ∈ J, |V (i+j-1) i j - W (i+j) i j| ≤
      C₀ / K * (q i ^ 2 * u j ^ 2) + C₁ / K * (q i * u j)) →
    (∀ i ∈ I, |X i - (𝔼 w ∈ law, cutoffDifference (T w) i * central w)| ≤
      B * (i.natAbs * q i / K)) →
    (∀ j ∈ J, |Y j - (𝔼 w ∈ law, cutoffDifference (U w) j * central w)| ≤
      B * (j.natAbs * u j / K)) →
    |(∑ z ∈ Z, E z (fun a x => d z a x (stop z a x) *
      ((if g z a x (z-stop z a x) then 1 else 0) - baseline z))) -
      (𝔼 w ∈ law, (↑(T w + U w) * central w))| ≤
      64*A*C*S^2/K + (C₀+C₁)*(64*A)^2*S^2/K +
        2*B*(64*A)*S^2/K + 2*B*(64*A)^2*S^3/(K*P) := by
  intro E F L X Y W V R hr hv hx hy
  let φ (w : Δ) (z : ℤ) := (z : ℝ) * central w
  have diff (w : Δ) (i : ℤ) : φ w i - φ w (i-1) = central w := by
    unfold φ
    push_cast
    ring
  have h := trial_stopped_comparison Z I J hI hJ aggregates orders stop g d
    hstop hg drift mask S A C K q u hS hA hC hK hq hM ho hd hp P B C₀ C₁ hP hB h₀ h₁
    hu huM hZ hZ' (fun i j => W (i+j) i j) law T U φ hT hU hr hv
    (by simpa only [diff] using hx) (by simpa only [diff] using hy)
    (by
      intro i hi j hj
      have hqi := (hq i hi).1
      have huj := (hu j hj).1
      change |W (i+j) i j - W (i+j) i j - _| ≤ _
      simp [diff]
      positivity)
  simpa only [φ, Int.cast_zero, zero_mul, sub_zero] using h

end Window.Pairs
