module

public import TauCeti.Analysis.Complex.Conformal.Schwarzian
public import Harmonic.Change
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

open Metric Complex Set Filter Topology
noncomputable section
namespace Harmonic

/-- A half-radius Cauchy estimate suffices for the shear term. -/
theorem second_bound {w : ℂ → ℂ} {M : ℝ}
    (ha : AnalyticOnNhd ℂ w (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, (1-‖z‖^2)*‖deriv w z‖ ≤ M) :
    ‖deriv (deriv w) 0‖ ≤ 8*M/3 := by
  have hi : closure (ball (0 : ℂ) (1/2)) ⊆ ball 0 1 :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num))
  have hd : DifferentiableOn ℂ (deriv w) (closure (ball 0 (1/2))) :=
    fun z hz => (ha z (hi hz)).deriv.differentiableAt.differentiableWithinAt
  have H := norm_deriv_le_of_forall_mem_sphere_norm_le (C := 4*M/3)
    (by norm_num : (0:ℝ) < 1/2) (show DiffContOnCl ℂ (deriv w) (ball 0 (1/2))
      from ⟨hd.mono subset_closure, hd.continuousOn⟩) (by
        intro z hz
        rw [mem_sphere, dist_zero_right] at hz
        have h := hb z (by rw [mem_ball, dist_zero_right, hz]; norm_num)
        rw [hz] at h
        linarith)
  linarith

theorem shear_bound {w : ℂ → ℂ} {S A v : ℂ} {M L : ℝ}
    (ha : AnalyticOnNhd ℂ w (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, (1-‖z‖^2)*‖deriv w z‖ ≤ M)
    (hs : ‖S‖ ≤ L) (hA : ‖A‖^2 ≤ 1+(L+M^2)/2)
    (hv : ‖v‖ = 1) (hl : L ≤ 1/1000) (hq : 1323/12800 * M^4 ≤ L) :
    ‖S + v * (deriv (deriv w) 0 - 2*A*deriv w 0) -
      3/2 * v^2 * deriv w 0 ^ 2‖ < 33/20 := by
  have h0 : ‖deriv w 0‖ ≤ M := by simpa using hb 0 (by simp)
  have hm := (norm_nonneg _).trans h0
  have h1 := small_M hl hq
  have h2 := small_A hl hm hq hA
  have h3 := second_bound ha hb
  refine lt_of_le_of_lt (norm_sub_le _ _) ?_
  refine lt_of_le_of_lt (add_le_add_left (norm_add_le _ _) _) ?_
  simp only [norm_mul, norm_pow, norm_div, norm_ofNat, hv, one_pow, mul_one, one_mul]
  have h4 := norm_sub_le (deriv (deriv w) 0) (2*A*deriv w 0)
  rw [norm_mul, norm_mul, norm_ofNat] at h4
  nlinarith [mul_le_mul h2 h0 (norm_nonneg _) (by norm_num), norm_nonneg (deriv w 0)]

/-- First three derivatives of a shear at a zero of the dilatation. -/
theorem shear_jet {h g w : ℂ → ℂ} {v : ℂ}
    (hh : AnalyticAt ℂ h 0) (hg : AnalyticAt ℂ g 0)
    (hw : AnalyticAt ℂ w 0) (h0 : w 0 = 0)
    (he : deriv g =ᶠ[𝓝 0] fun z => w z * deriv h z) :
    let F := fun z => h z + v * g z
    deriv F 0 = deriv h 0 ∧
    deriv (deriv F) 0 = deriv (deriv h) 0 + v * deriv w 0 * deriv h 0 ∧
    deriv (deriv (deriv F)) 0 = deriv (deriv (deriv h)) 0 +
      v * (deriv (deriv w) 0 * deriv h 0 + 2 * deriv w 0 * deriv (deriv h) 0) := by
  intro F
  have H : deriv F =ᶠ[𝓝 0] fun z => deriv h z + v * (w z * deriv h z) := by
    filter_upwards [hh.eventually_analyticAt, hg.eventually_analyticAt, he] with z a b e
    unfold F
    rw [deriv_fun_add a.differentiableAt (b.differentiableAt.const_mul _),
      deriv_const_mul _ b.differentiableAt, e]
  have H' : deriv (deriv F) =ᶠ[𝓝 0] fun z => deriv (deriv h) z +
      v * (deriv w z * deriv h z + w z * deriv (deriv h) z) := by
    refine H.deriv.trans ?_
    filter_upwards [hh.eventually_analyticAt, hw.eventually_analyticAt] with z a b
    exact (a.deriv.differentiableAt.hasDerivAt.add
      ((b.differentiableAt.hasDerivAt.mul a.deriv.differentiableAt.hasDerivAt).const_mul v)).deriv
  refine ⟨by simp [H.eq_of_nhds, h0], by rw [H'.eq_of_nhds, h0]; ring, ?_⟩
  rw [H'.deriv_eq]
  have d := hh.deriv.differentiableAt.hasDerivAt
  have d' := hh.deriv.deriv.differentiableAt.hasDerivAt
  have a := hw.differentiableAt.hasDerivAt
  have a' := hw.deriv.differentiableAt.hasDerivAt
  exact (d'.add (((a'.mul d).add (a.mul d')).const_mul v)).deriv.trans
    (by rw [h0]; ring)

theorem shear_identity {h g : ℂ → ℂ} {v : ℂ}
    (hh : AnalyticAt ℂ h 0) (hg : AnalyticAt ℂ g 0)
    (hd : deriv h 0 ≠ 0) (h0 : dil h g 0 = 0) :
    TauCeti.schwarzian (fun z => h z + v*g z) 0 =
      TauCeti.schwarzian h 0 + v * (deriv (deriv (dil h g)) 0 -
        2 * (logDeriv (deriv h) 0 / 2) * deriv (dil h g) 0) -
        3/2 * v^2 * deriv (dil h g) 0 ^ 2 := by
  have hw : AnalyticAt ℂ (dil h g) 0 := hg.deriv.div hh.deriv hd
  have he : deriv g =ᶠ[𝓝 0] fun z => dil h g z * deriv h z := by
    filter_upwards [hh.deriv.continuousAt.eventually_ne hd] with z hz
    exact (div_mul_cancel₀ _ hz).symm
  obtain ⟨a,b,c⟩ := shear_jet (v := v) hh hg hw h0 he
  simp only [TauCeti.schwarzian_def, iteratedDeriv_succ, iteratedDeriv_zero, a, b, c, logDeriv_apply]
  field_simp
  ring

theorem normalized_shear {h g : ℂ → ℂ} {M L : ℝ} {v : ℂ}
    (m : Good h g) (h0 : dil h g 0 = 0)
    (hb : ∀ z ∈ ball (0 : ℂ) 1, (1-‖z‖^2)*‖deriv (dil h g) z‖ ≤ M)
    (hs : ‖TauCeti.schwarzian h 0‖ ≤ L)
    (hA : ‖logDeriv (deriv h) 0 / 2‖^2 ≤ 1+(L+M^2)/2)
    (hv : ‖v‖ = 1) (hl : L ≤ 1/1000) (hq : 1323/12800 * M^4 ≤ L) :
    ‖TauCeti.schwarzian (fun z => h z + v*g z) 0‖ < 33/20 := by
  have hz : (0 : ℂ) ∈ ball 0 1 := by simp
  rw [shear_identity (m.hh 0 hz) (m.hg 0 hz) (m.hd 0 hz) h0]
  exact shear_bound (fun x hx => (m.hg x hx).deriv.div (m.hh x hx).deriv (m.hd x hx))
    hb hs hA hv hl hq

end Harmonic
