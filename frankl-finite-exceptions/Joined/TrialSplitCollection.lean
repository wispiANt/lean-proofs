module

public import Joined.TrialDriftBudget
public import Joined.TrialMixedBudget
public import Joined.TrialTerminal

@[expose] public section

open Finset
open scoped BigOperators
namespace Window.Pairs
set_option maxHeartbeats 2000000

private theorem sum_dev {ι : Type*} (I : Finset ι) (X Y M : ι → ℝ)
    (h : ∀ i ∈ I, |X i - Y i| ≤ M i) :
    |(∑ i ∈ I, X i) - ∑ i ∈ I, Y i| ≤ ∑ i ∈ I, M i := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

private theorem combine (a b c d e f g h : ℝ) :
    |a+b+c+d-(e+f+g)| ≤ (|d|+|c-h|)+((|a-e|+|b-f|)+|h-g|) := by
  rw [show a+b+c+d-(e+f+g) = (d+(c-h))+((a-e+(b-f))+(h-g)) by ring]
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _)
    ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)))

theorem trial_split_collection {Γ Ω Δ : Type*}
    (Z I J : Finset ℤ) (aggregates : ℤ → Finset Γ) (orders : ℤ → Γ → Finset Ω)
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
    (X Y : ℤ → ℝ) (W : ℤ → ℤ → ℤ → ℝ) (earlier : ℤ → ℤ → ℝ)
    (hstep : ∀ i ∈ I, ∀ j ∈ J, |earlier i j - W (i+j-1) i j| ≤
      C₀ / K * (q i ^ 2 * u j ^ 2) + C₁ / K * (q i * u j))
    (law : Finset Δ) (T U : Δ → ℤ) (φ : Δ → ℤ → ℝ)
    (hT : ∀ w ∈ law, cutoffSupport (T w) ⊆ I)
    (hU : ∀ w ∈ law, cutoffSupport (U w) ⊆ J) :
    let D (w : Δ) (i : ℤ) := φ w i - φ w (i-1)
    let earlierSum := ∑ z ∈ Z, ∑ i ∈ I.filter (fun i => z-i+1 ∈ J), earlier i (z-i+1)
    let laterSum := ∑ z ∈ Z, ∑ i ∈ I.filter (fun i => z-i ∈ J), W z i (z-i)
    let driftSum := ∑ z ∈ Z, ∑ i ∈ I, (baseline (z-i+1) - baseline z) *
      (𝔼 a ∈ aggregates z, 𝔼 x ∈ orders z a, if mask z i a x then drift z i a x else 0)
    (∀ i ∈ I, |X i - (𝔼 w ∈ law, cutoffDifference (T w) i * D w i)| ≤
      B * (i.natAbs * q i / K)) →
    (∀ j ∈ J, |Y j - (𝔼 w ∈ law, cutoffDifference (U w) j * D w j)| ≤
      B * (j.natAbs * u j / K)) →
    (∀ i ∈ I, ∀ j ∈ J, |W (i+j) i j - W (i+j-1) i j -
      (𝔼 w ∈ law, cutoffDifference (T w) i * cutoffDifference (U w) j *
        (D w (i+j) - D w (i+j-1)))| ≤
      B * (((i.natAbs : ℝ) + j.natAbs) * q i * u j / (K * P))) →
    |(∑ i ∈ I, X i) + (∑ j ∈ J, Y j) + (laterSum - earlierSum) + driftSum -
      (𝔼 w ∈ law, (φ w (T w + U w) - φ w 0))| ≤
      64*A*C*S^2/K + (C₀+C₁)*(64*A)^2*S^2/K +
        2*B*(64*A)*S^2/K + 2*B*(64*A)^2*S^3/(K*P) := by
  intro D earlierSum laterSum driftSum hx hy hz
  have hdr := trial_split_drift_budget Z I aggregates orders drift mask S A C K q
    hS hA hC hK hq hM ho hd hp
  have hmix := trial_mixed_rank_budget I J Z hZ hZ' W earlier S A K C₀ C₁
    hS hA hK h₀ h₁ q u hq hu hM huM hstep
  obtain ⟨h₁',h₂',h₃'⟩ := trial_private_rank_budget I J S A K P q u
    hS hA hK hP hq hu hM huM
  have hX := sum_dev I _ _ _ hx
  have hY := sum_dev J _ _ _ hy
  have hW := sum_dev I _ _ _ (fun i hi => sum_dev J _ _ _ (hz i hi))
  rw [← mul_sum] at hX hY
  simp only [← mul_sum] at hW
  have x := hX.trans (mul_le_mul_of_nonneg_left h₁' hB)
  have y := hY.trans (mul_le_mul_of_nonneg_left h₂' hB)
  have w := hW.trans (mul_le_mul_of_nonneg_left h₃' hB)
  have tel := trial_terminal_private_sum law I J T U φ hT hU
  dsimp only at tel
  rw [← tel]
  unfold earlierSum laterSum driftSum
  unfold D at x y w
  have hbound := add_le_add (add_le_add hdr hmix) (add_le_add (add_le_add x y) w)
  refine le_trans ?_ (hbound.trans_eq (by ring))
  exact combine _ _ _ _ _ _ _ _

end Window.Pairs
