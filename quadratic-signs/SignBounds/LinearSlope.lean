module
public import SignBounds.LinearSlopeTools
public import SignBounds.LinearRight
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section
namespace QuadraticSigns
open Finset Certificate
variable {n : ℕ}

def linearRate (ρ : ℝ) : ℝ :=
  if ρ ≤ 1/4 then 3/4 + 4/3*(ρ-1/4) else 3/4 + 7/5*(ρ-1/4)

def linearCap (ρ : ℝ) : ℝ := 1 + 32/15 * max (ρ-1/4) 0

theorem linear_parameters (ρ : ℝ) (hl : 0 ≤ ρ) (hu : ρ ≤ 3/10) :
    0 < linearRate ρ ∧ 1 ≤ linearCap ρ ∧ linearCap ρ ≤ 6/5 ∧
    3*ρ ≤ linearRate ρ * linearCap ρ ∧
    (spectrum.P 1 + kappa)*(ρ-1/4) + (linearCap ρ-1)/25 ≤ 3*kappa*(linearRate ρ-3/4) := by
  unfold linearRate linearCap
  split
  · rename_i h
    rw [max_eq_right (sub_nonpos.mpr h)]
    have h0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr kappa_bounds.1) (sub_nonpos.mpr h)
    refine ⟨by linarith, by norm_num, by norm_num, by linarith, by linarith⟩
  · rename_i h
    have h1 := sub_nonneg.mpr (le_of_not_ge h)
    rw [max_eq_left h1]
    have h0 := mul_le_mul_of_nonneg_right kappa_bounds.2 h1
    refine ⟨by linarith, by linarith, by linarith, ?_, by linarith⟩
    nlinarith [sq_nonneg (ρ-1/4)]

theorem linear_avg_cap (h : spectrum.PowerBound) (a : Fin n → ℝ) {u : ℝ}
    (hl : 1 ≤ u) (hu : u ≤ 6/5) (ha : ∑ i, a i^2 = 3) (hc : ∀ i, a i^2 ≤ u) :
    ∑ x, spectrum.P (lin a x) ≤ (Fintype.card (Cube n) : ℝ) *
      (3/4 * spectrum.P 1 + (u-1)/25) := by
  let K := 3/4 * spectrum.P 1 - spectrum.c 0 + (u-1)/25
  let w i := a i^2/3
  have hw : ∑ i, w i * K = K := by
    simp only [w, ← sum_mul, div_eq_mul_inv, ha]
    ring
  have hi (i) : w i * spectrum.H (a i) ≤ w i * K := by
    by_cases h0 : a i = 0
    · simp [w, h0]
    apply mul_le_mul_of_nonneg_left _ (by unfold w; positivity)
    rw [← LinSpectrum.H_abs]
    rcases le_or_gt |a i| 1 with hl'|hl'
    · have hh := (h _ (abs_pos.mpr h0) hl').1
      unfold K
      linarith
    have hh := power_right _ hl' (by rw [sq_abs]; exact (hc i).trans hu)
    rw [sq_abs] at hh
    unfold K
    linarith [hc i]
  apply (spectrum.avg a ha).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := (sum_le_sum (s := univ) fun i _ => hi i).trans_eq hw
  change spectrum.c 0 + ∑ i, w i * spectrum.H (a i) ≤ _
  unfold K at hh
  linarith

/-- Both slopes of CLOSED (2), allowing an upper bound on the actual support mass. -/
theorem linear_slope (h : spectrum.PowerBound) (B : Finset (Cube n)) (ρ : ℝ)
    (hb : (B.card : ℝ) ≤ ρ*Fintype.card (Cube n)) (hr : ρ ≤ 3/10) (a : Fin n → ℝ) :
    (∑ x ∈ B, lin a x^2) ≤ linearRate ρ * (∑ x, lin a x^2) := by
  let N := (Fintype.card (Cube n) : ℝ)
  have hn : 0 < N := by unfold N; positivity
  change (B.card : ℝ) ≤ ρ*N at hb
  have hl : 0 ≤ ρ := by
    apply le_of_mul_le_mul_right _ hn
    rw [zero_mul]
    exact (Nat.cast_nonneg _).trans hb
  obtain ⟨hc,hu,hu',h1,h2⟩ := linear_parameters ρ hl hr
  refine linear_transfer B _ (linearCap ρ) hc (by linarith) ?_ ?_ a
  · change 3*(B.card : ℝ) ≤ linearRate ρ*N*linearCap ρ
    linarith [mul_le_mul_of_nonneg_right h1 hn.le]
  intro b hb' hi
  have hh := (spectrum.majorant_sum spectrum_majorant B b hb').trans
    (linear_avg_cap h b hu hu' hb' hi)
  have h3 := mul_le_mul_of_nonneg_right hb (add_nonneg spectrum_majorant.hp spectrum_majorant.hk.le)
  apply le_of_mul_le_mul_left _ spectrum_majorant.hk
  have h4 := mul_le_mul_of_nonneg_left h2 hn.le
  unfold N at h3 h4
  linarith only [hh,h3,h4]

end QuadraticSigns
