module

public import FixedProof.ReadingIdentity
public import FixedProof.Choice

@[expose] public section

open Finset MeasureTheory

namespace Nonlinear
noncomputable section

def radialRate (r : ℕ) (lam : ℝ) : ℝ := ((r : ℝ) - 1) * lam / (2 * r)

theorem scalarWeight_rate {r : ℕ} (hr : 2 ≤ r) (lam y : ℝ) :
    scalarWeight r (radialRate r lam) y = Curved.weight lam y := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  unfold scalarWeight radialRate Curved.weight
  congr 1
  field_simp [show (r : ℝ) ≠ 0 by linarith, show (r : ℝ) - 1 ≠ 0 by linarith]

theorem scalarWeight_rate_four {r : ℕ} (hr : 2 ≤ r) (lam y : ℝ) :
    scalarWeight r (4 * radialRate r lam) y = Real.exp (-2 * lam * y ^ 2) := by
  rw [show 4 * radialRate r lam = radialRate r (4 * lam) by unfold radialRate; ring,
    scalarWeight_rate hr, Curved.weight]
  congr 1
  ring

set_option maxHeartbeats 600000 in
/-- The distinguished and cross estimates with one coefficient κ for the
whole compact rate interval. C₁ and δ are chosen in that order, and the
energy threshold is uniform in the finite conditional data. -/
theorem gaussian_comparison {r : ℕ} (hr : 3 ≤ r) {lo hi C₀ α' α : ℝ}
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hC₀ : 8 * hi ≤ C₀)
    (hα' : 1 / ((r : ℝ) - 1) < α') (hgap : α' < α) (hα : α < 1) :
    ∃ κ > 0, κ ≤ 1 / 4 ∧ ∀ {C₁ : ℝ}, 0 ≤ C₁ → ∀ {δ : ℝ}, 0 < δ →
      ∃ qmax > 0, ∀ {lam Q Q₀ : ℝ}, lo ≤ lam → lam ≤ hi → 0 ≤ Q → Q ≤ Q₀ → Q₀ ≤ qmax →
        ∀ (i j : Fin r) (y z : ℝ),
        let W := matchedWeight j (radialRate r lam) κ Q
        let φ := Curved.weight lam y
        let φ₂ := Real.exp (-2 * lam * y ^ 2)
        let q := distinguishedMean δ α' α i Q W y
        let D := crossMean C₀ δ α' α i Q W y z
        let C := 4 * ((r : ℝ) - 1) ^ 2 * Real.exp (3 * C₀)
        0 ≤ q ∧ (2 * δ ≤ |y| → φ * (1 - Real.exp (-(slope C₀ y) / 2) / 2) ≤ q) ∧
        (Q₀ = 0 → D = 0) ∧
        (0 < Q₀ → D ≤ C * Real.exp (-((1 - α / ((r : ℝ) - 1)) ^ 2 * δ ^ 2) / (4 * Q₀)) *
          ((z - y) ^ 2 * φ * Real.exp (-C₁ * |y|))) ∧
        (barP i Q (linearSystem δ α' α W z) y +
          (∑ l, barP i Q (nonlinearSystem C₀ δ α' α W l i z) y) =
          z * (φ - κ * φ₂) + q * penalty C₀ y (z - y) - D) := by
  have hr2 : 2 ≤ r := by omega
  have hr2' : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  have b0 : (0 : ℝ) < r - 1 := by linarith
  have r0 : (0 : ℝ) < r := by linarith
  have hi0 : 0 < hi := hlo.trans_le hhi
  have C0 : 0 ≤ C₀ := by linarith
  have α0 : 0 ≤ α' := (by positivity : (0 : ℝ) ≤ 1 / ((r : ℝ) - 1)).trans hα'.le
  obtain ⟨κ, κ0, _, κcap, Hκ⟩ := Curved.choose_kappa (cap := 1 / 4) hlo C0 (by norm_num)
  refine ⟨κ, κ0, κcap, ?_⟩
  intro C₁ C1 δ δ0
  obtain ⟨ql, ql0, lower⟩ := distinguished_lower hr2 δ0 C0 hα' hgap
  obtain ⟨qc, qc0, cross⟩ := crossMean_bound hr2 δ0 α0 hgap hα C0 C1
  let qmax := min (min ql qc) (1 / (8 * hi))
  refine ⟨qmax, lt_min (lt_min ql0 qc0) (by positivity), ?_⟩
  intro lam Q Q₀ hlam hlamhi hQ hQQ hq i j y z
  let a := radialRate r lam
  have lam0 : 0 ≤ lam := hlo.le.trans hlam
  have a0 : 0 ≤ a := by unfold a radialRate; positivity
  have ahi : a ≤ hi := by
    unfold a radialRate
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ ((r : ℝ) - 1) * hi := mul_le_mul_of_nonneg_left hlamhi b0.le
      _ ≤ hi * (2 * r) := by nlinarith only [hi0, mul_nonneg hi0.le r0.le]
  have hsmall : 4 * a * Q ≤ 1 / 2 := by
    have qhi := (le_div_iff₀ (by positivity : 0 < 8 * hi)).mp
      (hQQ.trans (hq.trans (min_le_right _ _)))
    nlinarith only [mul_le_mul_of_nonneg_right ahi hQ, qhi]
  have hφ := scalarWeight_rate hr2 lam y
  have hφ₂ := scalarWeight_rate_four hr2 lam y
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply integral_nonneg
    intro g
    exact mul_nonneg (matchedWeight_nonneg hr2 j a0 κcap hQ hsmall _)
      (mask_nonneg δ α' α i _)
  · intro hy
    have hc := Hκ lam hlam y
    have hm := lower a0 κ0.le κcap hQ (hQQ.trans (hq.trans
      ((min_le_left _ _).trans (min_le_left _ _)))) hsmall i j y hy
    rw [show a = radialRate r lam by rfl] at hm
    rw [hφ, hφ₂] at hm
    exact hm hc
  · intro hz
    have hQzero : Q = 0 := le_antisymm (hQQ.trans_eq hz) hQ
    rw [hQzero]
    exact crossMean_zero hr2 δ0 α0 hgap hα i _ y z
  · intro hQ0
    have h := cross a0 κ0.le κcap hQ hQ0 hQQ (hq.trans
      ((min_le_left _ _).trans (min_le_right _ _))) hsmall i j y z
    rw [show a = radialRate r lam by rfl, hφ] at h
    exact h
  · have h := reading_identity (α' := α') (α := α) (a := radialRate r lam) (κ := κ) (Q := Q)
        hr2 δ0 C0 i j a0 κ0.le κcap hQ hsmall y z
    dsimp only at h
    rw [hφ, hφ₂] at h
    exact h

end
end Nonlinear
