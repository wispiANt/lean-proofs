module

public import FixedProof.Compose.Test57
public import FixedProof.NonlinearJets
public import FixedProof.UniformCharge
public import FixedProof.ReadingTailBudget

@[expose] public section

namespace Nonlinear

open Finset Last Last.Comp
open scoped BigOperators Pointwise

theorem freeQ_le_norm {n m : ℕ} (c : Fin n → ℝ) (H R : Finset (Fin n)) :
    freeQ m c H R ≤ normSq c / m := by
  unfold freeQ
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have bound (X Y : Finset (Fin n)) :
      ∑ x ∈ X \ Y, (c x - mu c (X \ Y)) ^ 2 ≤ ∑ x ∈ X, c x ^ 2 :=
    (sq_center _ c).2.trans (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => sq_nonneg _)
  unfold normSq
  rw [← sum_add_sum_compl (inside n m) (fun x => c x ^ 2)]
  exact add_le_add (bound (inside n m) H) (bound (inside n m)ᶜ R)

theorem radial_rate_interval {r : ℕ} (hr : 3 ≤ r) {lam : ℝ}
    (lo : (r : ℝ) ≤ lam) (hi : lam ≤ 6 * (r : ℝ)) :
    1 ≤ radialRate r lam ∧ radialRate r lam ≤ 3 * (r : ℝ) ∧
      2 * (radialRate r lam * ((r : ℝ) / ((r : ℝ) - 1))) = lam := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  have b0 : 0 < (r : ℝ) - 1 := by linarith
  have a : 0 ≤ ((r : ℝ) - 1) / (2 * r) := by positivity
  have eq : radialRate r lam = (((r : ℝ) - 1) / (2 * r)) * lam := by
    unfold radialRate
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [eq, ← mul_div_right_comm, le_div_iff₀ (by positivity)]
    nlinarith only [r3, mul_le_mul_of_nonneg_left lo b0.le]
  · rw [eq, ← mul_div_right_comm, div_le_iff₀ (by positivity)]
    nlinarith only [r0, mul_le_mul_of_nonneg_left hi b0.le]
  · unfold radialRate
    field_simp

/-- The same analytic parameters work for both row laws. The energy and
smoothness thresholds follow the clipping parameter in the quantifiers. -/
theorem clipped_parameters {r : ℕ} (hr : 3 ≤ r) :
    ∃ κ > 0, κ ≤ 1 / 4 ∧
    ∀ {C₁ : ℝ}, 0 ≤ C₁ → ∀ {δ : ℝ}, 0 < δ →
    ∃ qmax : ℝ, ∃ A > 0, 0 < qmax ∧
    ∀ {lam Q Q₀ : ℝ}, (r : ℝ) ≤ lam → lam ≤ 6 * (r : ℝ) →
      0 ≤ Q → Q ≤ Q₀ → Q₀ ≤ qmax → ∀ (j : Fin r),
      let C₀ := 48 * (r : ℝ)
      let α' := (2 : ℝ) / 3
      let α := (5 : ℝ) / 6
      let a := radialRate r lam
      let W := matchedWeight j a κ Q
      4 * a * Q ≤ 1 / 2 ∧ Smo (linearSystem δ α' α W) A ∧
      (∀ i l, Smo (nonlinearSystem C₀ δ α' α W i l) A) ∧
      ∀ i y z, uniformCharge lam C₀ C₁ δ (readingTail r C₀ α δ Q₀) y z ≤
        distinguishedMean δ α' α i Q W y * penalty C₀ y (z - y) -
          crossMean C₀ δ α' α i Q W y z := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  have ab : 1 / ((r : ℝ) - 1) < 2 / 3 := by
    rw [div_lt_iff₀ (by linarith : 0 < (r : ℝ) - 1)]
    linarith
  obtain ⟨κ, κ0, κ4, lower⟩ := gaussian_uniformCharge_lower hr r0
    (by linarith : (r : ℝ) ≤ 6 * r) (le_of_eq (by ring : 8 * (6 * (r : ℝ)) = 48 * r)) ab
    (by norm_num : (2 : ℝ) / 3 < 5 / 6) (by norm_num : (5 : ℝ) / 6 < 1)
  refine ⟨κ, κ0, κ4, ?_⟩
  intro C₁ C10 δ δ0
  obtain ⟨q, q0, hq⟩ := lower C10 δ0
  obtain ⟨A, A0, jets⟩ := weighted_systems (by omega : 2 ≤ r)
    (aMax := 3 * (r : ℝ)) (α' := (2 : ℝ) / 3) (α := 5 / 6)
    one_pos δ0 (show 0 ≤ 48 * (r : ℝ) by positivity)
  refine ⟨min q (1 / (24 * (r : ℝ))), A, A0,
    lt_min q0 (by positivity), ?_⟩
  intro lam Q Q₀ l1 l2 Q0 Qle Qsmall j C₀ α' α a W
  obtain ⟨a1, a2, _⟩ := radial_rate_interval hr l1 l2
  have little : 4 * a * Q ≤ 1 / 2 := by
    have h := Qle.trans (Qsmall.trans (min_le_right _ _))
    have t := (le_div_iff₀ (show 0 < 24 * (r : ℝ) by positivity)).mp h
    nlinarith only [t, mul_le_mul_of_nonneg_right a2 Q0]
  obtain ⟨linear, nonlinear⟩ := jets a1 a2 κ0.le κ4 Q0 little j
  exact ⟨little, linear, nonlinear, fun i y z =>
    hq l1 l2 Q0 Qle (Qsmall.trans (min_le_left _ _)) i j y z⟩

end Nonlinear
