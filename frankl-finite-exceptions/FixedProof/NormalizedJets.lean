module

public import FixedProof.CutoffJets

@[expose] public section

open Finset
open scoped ContDiff

namespace Nonlinear
noncomputable section

variable {r : ℕ}

def cutoffWeight (i j k : Fin r) (M : (Fin r → ℝ) → ℝ)
    (C₀ β a κ Q z : ℝ) (x : Fin r → ℝ) : ℝ :=
  matchedWeight k a κ Q x * M x *
    Real.exp (slope C₀ (x i) * saturation (β * (z - x j)))

set_option maxHeartbeats 900000 in
theorem normalized_cutoff_jets (hr : 2 ≤ r) (i j : Fin r) (N : ℕ)
    {aMin aMax B C₀ : ℝ} {M : (Fin r → ℝ) → ℝ}
    (hM : Function.HasTemperateGrowth M) (hmin : 0 < aMin) (hC₀ : 0 ≤ C₀) :
    ∃ C > 0, ∀ {a κ Q : ℝ}, aMin ≤ a → a ≤ aMax → 0 ≤ κ → κ ≤ 1 / 4 →
      0 ≤ Q → 4 * a * Q ≤ 1 / 2 → ∀ k : Fin r, ∀ β : ℝ, |β| ≤ B → ∀ z : ℝ,
      ∀ n ≤ N, ∀ x : Fin r → ℝ,
      ‖iteratedFDeriv ℝ n (cutoffWeight i j k M C₀ β a κ Q z) x‖ ≤
        C * Real.exp (-(aMin / 4) * ‖x‖ ^ 2) := by
  obtain ⟨C, C0, H⟩ := radial_cutoff_jets (r := r) (aMax := 4 * aMax) (B := B)
    i j N hM hmin hC₀
  refine ⟨3 * C, by positivity, ?_⟩
  intro a κ Q ha ha' hκ hκ' hQ hq k β hβ z n hn x
  have a0 : 0 ≤ a := hmin.le.trans ha
  have AM0 : 0 ≤ aMax := a0.trans ha'
  have hq' : a * Q ≤ 1 / 2 := by nlinarith [mul_nonneg a0 hQ]
  let V := fun a (x : Fin r → ℝ) => M x *
    Real.exp (-a * (∑ l, x l ^ 2) + slope C₀ (x i) * saturation (β * (z - x j)))
  let a₁ := (kap k a Q)⁻¹
  let a₂ := κ * (kap k (4 * a) Q)⁻¹
  have norm1 : |a₁| ≤ 2 := by
    have kp := kap_half hr k a0 hQ hq'
    unfold a₁
    have h : 0 < kap k a Q := by linarith
    rw [abs_of_nonneg (by positivity), inv_eq_one_div, div_le_iff₀ h]
    linarith
  have norm2 : |a₂| ≤ 1 := by
    have kp := kap_half hr k (by positivity : 0 ≤ 4 * a) hQ hq
    unfold a₂
    have h : 0 < kap k (4 * a) Q := by linarith
    rw [abs_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_iff₀ h, one_mul]
    linarith
  have eq : cutoffWeight i j k M C₀ β a κ Q z =
      fun x => a₁ • V a x - a₂ • V (4 * a) x := by
    funext x
    unfold cutoffWeight matchedWeight normalizedWeight gw V a₁ a₂
    rw [Real.exp_add, Real.exp_add]
    simp only [smul_eq_mul, div_eq_mul_inv]
    ring_nf
  have smoothV (s : ℝ) : ContDiff ℝ ∞ (V s) := by
    apply hM.1.mul
    have hs : ContDiff ℝ ∞ (fun x : Fin r → ℝ => -s * (∑ l, x l ^ 2)) :=
      contDiff_const.mul radial_energy_growth.1
    have hA := (smooth_slope C₀).comp (contDiff_apply ℝ (fun _ : Fin r => ℝ) i)
    have hp := smooth_saturation.comp (contDiff_const.mul
      (contDiff_const.sub (contDiff_apply ℝ (fun _ : Fin r => ℝ) j)) :
      ContDiff ℝ ∞ fun x : Fin r → ℝ => β * (z - x j))
    exact (hs.add (hA.mul hp)).exp
  have smooth1 := (smoothV a).const_smul a₁
  have smooth2 := (smoothV (4 * a)).const_smul a₂
  rw [eq]
  change ‖iteratedFDeriv ℝ n ((fun x => a₁ • V a x) - fun x => a₂ • V (4 * a) x) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply (smooth1.contDiffAt.of_le (by simp))
    (smooth2.contDiffAt.of_le (by simp)),
    iteratedFDeriv_const_smul_apply' ((smoothV a).contDiffAt.of_le (by simp)),
    iteratedFDeriv_const_smul_apply' ((smoothV (4 * a)).contDiffAt.of_le (by simp))]
  have h1 : ‖iteratedFDeriv ℝ n (V a) x‖ ≤ C * Real.exp (-(aMin / 4) * ‖x‖ ^ 2) :=
    H a ⟨ha, by linarith⟩ β hβ z n hn x
  have h2 : ‖iteratedFDeriv ℝ n (V (4 * a)) x‖ ≤ C * Real.exp (-(aMin / 4) * ‖x‖ ^ 2) :=
    H (4 * a) ⟨by linarith, by linarith⟩ β hβ z n hn x
  apply (norm_sub_le _ _).trans
  simp only [norm_smul, Real.norm_eq_abs]
  have h := add_le_add (mul_le_mul norm1 h1 (norm_nonneg _) (by norm_num))
    (mul_le_mul norm2 h2 (norm_nonneg _) (by norm_num))
  exact h.trans_eq (by ring)

end
end Nonlinear
