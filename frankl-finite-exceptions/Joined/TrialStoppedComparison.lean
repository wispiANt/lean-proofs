module

public import Joined.TrialSplitCollection
public import Joined.TrialStoppedExpansion

@[expose] public section

open Finset
open scoped BigOperators
namespace Window.Pairs
set_option maxHeartbeats 3000000

theorem trial_stopped_comparison {Γ Ω Δ : Type*}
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
    (H : ℤ → ℤ → ℝ)
    (law : Finset Δ) (T U : Δ → ℤ) (φ : Δ → ℤ → ℝ)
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
    |(∑ z ∈ Z, E z (fun a x => d z a x (stop z a x) *
      ((if g z a x (z-stop z a x) then 1 else 0) - baseline z))) -
      (𝔼 w ∈ law, (φ w (T w + U w) - φ w 0))| ≤
      64*A*C*S^2/K + (C₀+C₁)*(64*A)^2*S^2/K +
        2*B*(64*A)*S^2/K + 2*B*(64*A)^2*S^3/(K*P) := by
  intro E F L X Y W V R hr hv D hx hy hw
  let M (z i j : ℤ) := if z = i+j then W z i j else H i j
  let N (i j : ℤ) := V (i+j-1) i j
  have step (i) (hi : i ∈ I) (j) (hj : j ∈ J) :
      |N i j - M (i+j-1) i j| ≤ C₀ / K * (q i ^ 2 * u j ^ 2) + C₁ / K * (q i * u j) := by
    rw [show M (i+j-1) i j = H i j by simp [M]]
    exact hv i hi j hj
  have hc := trial_split_collection Z I J aggregates orders drift mask S A C K q u hS hA hC hK
    hq hM ho hd hp P B C₀ C₁ hP hB h₀ h₁ hu huM hZ hZ' X Y M N step law T U φ hT hU
    hx hy (by
      intro i hi j hj
      rw [show M (i+j) i j = W (i+j) i j by simp [M],
        show M (i+j-1) i j = H i j by simp [M]]
      exact hw i hi j hj)
  refine le_trans (le_of_eq ?_) hc
  apply congrArg abs
  apply congrArg (fun v => v - (𝔼 w ∈ law, (φ w (T w + U w) - φ w 0)))
  refine (trial_stopped_expansion Z I J hI hJ aggregates orders stop g d hstop hg).trans ?_
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (congrArg₂ (· - ·) ?_ ?_)) ?_
  · refine sum_congr rfl fun z _ => sum_congr rfl fun i _ => ?_
    exact (show M z i (z-i) = W z i (z-i) by simp [M]).symm
  · refine sum_congr rfl fun z _ => sum_congr rfl fun i _ => ?_
    exact (show N i (z-i+1) = V z i (z-i+1) by unfold N; rw [show i+(z-i+1)-1 = z by omega]).symm
  · refine sum_congr rfl fun z hz => sum_congr rfl fun i hi => ?_
    by_cases h : baseline (z-i+1) = baseline z
    · rw [h, sub_self, zero_mul, zero_mul]
    · exact congrArg (fun v => (baseline (z-i+1) - baseline z) * v) (hr z hz i hi h)

end Window.Pairs
