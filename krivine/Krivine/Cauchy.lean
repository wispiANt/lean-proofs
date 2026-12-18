module
public import Krivine.Pool

@[expose] public section

noncomputable section
namespace Krivine
open PowerSeries Metric

theorem jet_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet (f - g) = jet f - jet g := by
  ext n
  rw [map_sub, jet, jet, jet, coeff_mk, coeff_mk, coeff_mk,
    iteratedDeriv_sub hf.contDiffAt hg.contDiffAt, sub_div]

variable {G : ℂ → ℂ} {P : PowerSeries ℂ}
  (h : Good G) (hp : constantCoeff P = 0) (hp1 : coeff 1 P = 1)
  (hjet : jet G = subst (jet Complex.sin) P) {r m : ℝ} (hr : 0 < r)
  (hr' : r < Real.pi/2) (hm : 0 < m)
  (hb : ∀ z, ‖z‖ = r → m ≤ ‖G z‖)

include h hp hp1 hjet hr hr' hm hb

theorem direct_bound (n : ℕ) :
    ‖coeff (n+1) (rev P)‖ ≤ r * Real.cosh r / ((n:ℝ)+1) * (1/m)^(n+1) := by
  have hbound : ∀ z ∈ sphere (0:ℂ) r, ‖(Complex.cos * quotient G ^ (n+1)) z‖ ≤
      Real.cosh r * (r/m)^(n+1) := by
    intro z hz
    have he : ‖z‖ = r := by simpa [Metric.mem_sphere] using hz
    have hn : z ≠ 0 := norm_pos_iff.mp (he.symm ▸ hr)
    have hq : ‖quotient G z‖ ≤ r/m := by
      rw [h.q_eq hn, norm_mul, norm_inv, he, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hr.le hm (hb z he)
    rw [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow]
    exact mul_le_mul ((Disk.norm_cos_le_cosh _).trans_eq (congrArg Real.cosh he))
      (pow_le_pow_left₀ (norm_nonneg _) hq _) (by positivity) (Real.cosh_pos _).le
  have ht := jet_bound hr (h.analytic_circle (n+1) hr') hbound n
  rw [← formula h hp hp1 hjet, norm_mul, ← Nat.cast_add_one, Complex.norm_natCast,
    Nat.cast_add_one] at ht
  apply (le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (n:ℝ)+1))
  refine ht.trans_eq ?_
  field_simp
  ring

theorem diff_bound {D : ℝ} (hmr : m ≤ r)
    (hd : ∀ z, ‖z‖ = r → ‖G z - z‖ ≤ D) (n : ℕ) :
    ‖coeff (n+1) (rev P) - coeff (n+1) (jet Complex.sin)‖ ≤
      r * Real.cosh r * D * (1/m)^(n+2) := by
  let f := Complex.cos * quotient G ^ (n+1)
  have hbound : ∀ z ∈ sphere (0:ℂ) r, ‖(f - Complex.cos) z‖ ≤
      Real.cosh r * r^(n+1) * (((n:ℝ)+1) * (m⁻¹)^(n+2) * D) := by
    intro z hz
    have he : ‖z‖ = r := by simpa [Metric.mem_sphere] using hz
    have hn : z ≠ 0 := norm_pos_iff.mp (he.symm ▸ hr)
    have ha := Probe.reciprocal_diff hm (hb z he) (hmr.trans_eq he.symm) n
    have e : (f - Complex.cos) z =
        Complex.cos z * z^(n+1) * ((G z)⁻¹^(n+1) - z⁻¹^(n+1)) := by
      unfold f
      rw [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, h.q_eq hn, mul_pow]
      rw [mul_sub, mul_assoc, mul_assoc, ← mul_pow z z⁻¹, mul_inv_cancel₀ hn, one_pow, mul_one]
    rw [e, norm_mul, norm_mul, norm_pow, he]
    apply mul_le_mul _ (ha.trans (mul_le_mul_of_nonneg_left (hd z he) (by positivity)))
      (norm_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_right
      ((Disk.norm_cos_le_cosh _).trans_eq (congrArg Real.cosh he)) (by positivity)
  have hf : AnalyticAt ℂ f 0 := Complex.analyticAt_cos.mul
    ((h.q_analytic (by simp [Real.pi_pos])).pow _)
  have hdc : DiffContOnCl ℂ Complex.cos (ball 0 r) := Complex.differentiable_cos.diffContOnCl
  have ht := jet_bound hr ((h.analytic_circle (n+1) hr').sub hdc) hbound n
  rw [jet_sub hf Complex.analyticAt_cos, map_sub, ← formula h hp hp1 hjet,
    ← jet_sin, coeff_derivative, mul_comm (coeff _ _), ← mul_sub, norm_mul,
    ← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one] at ht
  apply (le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (n:ℝ)+1))
  refine ht.trans_eq ?_
  field_simp
  ring

end Krivine
