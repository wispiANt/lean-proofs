module

public import Harmonic.Family
public import PaperLib.Analysis.HarmonicMapping.Schwarzian

@[expose] public section

open Metric Complex Set Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Harmonic

/-- Pointwise speeds of normalized maps. Taking the supremum over
maps and points together avoids an attainment assumption. -/
def speeds (L : ℝ) : Set ℝ :=
  {s | ∃ h g : ℂ → ℂ, DiskMap h g ∧
    harmonicSchwarzianNorm (mapping h g) (ball 0 1) ≤ ENNReal.ofReal L ∧
    ∃ z ∈ ball (0 : ℂ) 1, speed h g z = s}

def R (L : ℝ) := sSup (speeds L)

theorem quadratic_value {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖harmonicSchwarzian (mapping id (quadratic t)) z‖ =
      3/2 * (t^4*‖z‖^2) / (1-t^2*‖z‖^2)^2 := by
  have m := quadratic_map ht ht'
  have hω := m.hw z hz
  have hs := harmonicSchwarzian_add_conj_eq (f := mapping id (quadratic t))
    (by rfl) (m.hh z hz) (m.hg z hz) (m.hd z hz) hω
  have hI : TauCeti.schwarzian id z = 0 := by
    rw [show (id : ℂ → ℂ) = fun y => 1*y+0 by ext; simp, TauCeti.schwarzian_affine]
  have he : 0 < 1 - t^2*‖z‖^2 := by
    rw [quadratic_dil, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg ht] at hω
    nlinarith [mul_nonneg ht (norm_nonneg z)]
  have hn : ‖1 - ((t*‖z‖ : ℝ) : ℂ)^2‖ = 1 - t^2*‖z‖^2 := by
    rw [← ofReal_pow, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, mul_pow,
      abs_of_pos he]
  push_cast at hn
  rw [mul_pow] at hn
  rw [hs, hI]
  change ‖0 + conj (dil id (quadratic t) z) / (1 - (‖dil id (quadratic t) z‖ : ℂ)^2) *
    (logDeriv (deriv id) z * deriv (dil id (quadratic t)) z -
      iteratedDeriv 2 (dil id (quadratic t)) z) -
    3/2 * (deriv (dil id (quadratic t)) z * conj (dil id (quadratic t) z) /
      (1 - (‖dil id (quadratic t) z‖ : ℂ)^2))^2‖ = _
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, quadratic_dil_deriv]
  simp [logDeriv_apply, quadratic_dil, abs_of_nonneg ht, norm_pow, mul_pow]
  rw [hn]
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

theorem quadratic_norm {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    harmonicSchwarzianNorm (mapping id (quadratic t)) (ball 0 1) ≤
      ENNReal.ofReal (2/9 * t^4 / (1-t^2)^2) := by
  apply (harmonicSchwarzianNorm_ball_le_iff (by positivity)).mpr
  intro z hz
  rw [quadratic_value ht ht' hz]
  have hz' : ‖z‖ < 1 := by simpa using hz
  exact example_bound ht ht' (by nlinarith [norm_nonneg z])

theorem parameter_le_R {L : ℝ} (hl : 0 ≤ L) : parameter L ≤ R L := by
  have ht : 0 ≤ parameter L := Real.sqrt_nonneg _
  have hs := quadratic_norm ht (parameter_lt L)
  rw [cost hl] at hs
  apply le_csSup (s := speeds L)
  · refine ⟨1, ?_⟩
    rintro _ ⟨h, g, m, _, z, hz, rfl⟩
    exact m.speed_le_one hz
  exact ⟨id, quadratic _, quadratic_map ht (parameter_lt L), hs, 0, by simp, quadratic_speed ht⟩

theorem sharp_lower {a : ℝ} (ha : a < 9/2) :
    ∀ᶠ L in 𝓝[>] (0 : ℝ), a < R L ^ 4 / L := by
  filter_upwards [parameter_limit.eventually (lt_mem_nhds ha), self_mem_nhdsWithin]
    with L hL hpos
  change 0 < L at hpos
  exact lt_of_lt_of_le hL (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (parameter_le_R hpos.le) 4) hpos.le)

end Harmonic
