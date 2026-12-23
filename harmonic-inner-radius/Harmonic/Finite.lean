module

public import Harmonic.Maximum
public import Harmonic.Radius

@[expose] public section
open Complex Metric Filter Set Topology TauCeti
open scoped ComplexConjugate ENNReal
noncomputable section
namespace Harmonic

variable {h g : ℂ → ℂ} {r L : ℝ}

def shrink (r : ℝ) (x : ℂ) := (r:ℂ)*x

theorem shrink_deriv (r : ℝ) (x : ℂ) : deriv (shrink r) x = r := by unfold shrink; simp

theorem shrink_map (hr : 0 < r) (hr' : r < 1) : MapsTo (shrink r) K D := by
  intro x hx
  rw [mem_ball_zero_iff, shrink, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr]
  exact (mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hx)).trans_lt hr'

theorem shrink_pre (hr : 0 < r) (hr' : r < 1) : Pre (shrink r) := by
  refine ⟨fun _ _ => analyticAt_const.mul analyticAt_id,
    fun _ hx => shrink_map hr hr' (ball_subset_closedBall hx),
    fun x _ => ?_,fun x _ => ?_,fun x _ => ?_⟩
  · rw [shrink_deriv]; exact_mod_cast hr.ne'
  · unfold shrink; simpa using schwarzian_affine r 0 x
  rw [shrink_deriv, shrink, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr]
  nlinarith [mul_nonneg (show 0 ≤ r-r^2 by nlinarith) (sq_nonneg ‖x‖)]

theorem Good.extended (m : Good h g) (hr : 0 < r) (hr' : r < 1) :
    Extended (h ∘ shrink r) (g ∘ shrink r) := by
  have ha : AnalyticOnNhd ℂ (shrink r) K := fun _ _ => analyticAt_const.mul analyticAt_id
  have p := shrink_map hr hr'
  have hd (x : ℂ) : deriv (shrink r) x ≠ 0 := by rw [shrink_deriv]; exact_mod_cast hr.ne'
  refine ⟨m.hh.comp ha p, m.hg.comp ha p, fun x hx => ?_,fun x hx => ?_⟩
  · rw [deriv_comp x (m.hh _ (p hx)).differentiableAt (ha _ hx).differentiableAt]
    exact mul_ne_zero (m.hd _ (p hx)) (hd x)
  rw [dil, deriv_comp x (m.hg _ (p hx)).differentiableAt (ha _ hx).differentiableAt,
    deriv_comp x (m.hh _ (p hx)).differentiableAt (ha _ hx).differentiableAt,
    mul_div_mul_right _ _ (hd x)]
  exact m.hw _ (p hx)

theorem scale_limit (z : ℂ) :
    Tendsto (fun r : ℝ => (1-‖z/(r:ℂ)‖^2)*r) (𝓝[<] 1) (𝓝 (1-‖z‖^2)) := by
  have H : ContinuousAt (fun r : ℝ => (1-‖z/(r:ℂ)‖^2)*r) 1 := by
    fun_prop (disch := norm_num)
  simpa using H.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))

theorem shrink_inv {z : ℂ} (h : ‖z‖ < r) :
    z/(r:ℂ) ∈ D ∧ shrink r (z/(r:ℂ)) = z := by
  have hr := (norm_nonneg _).trans_lt h
  constructor
  · rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hr, div_lt_one hr]
    exact h
  exact mul_div_cancel₀ _ (ofReal_ne_zero.mpr hr.ne')

theorem Good.boundary (m : Good h g) (b : bounded h g (1/1000))
    (u : ℂ) (hu : ‖u‖ = 1) (z : ℂ) (hz : z ∈ D) :
    (1-‖z‖^2)^2 * ‖shearS h g u z‖ ≤ 2 := by
  apply le_of_tendsto (((scale_limit z).pow 2).mul_const ‖shearS h g u z‖)
  filter_upwards [Ioo_mem_nhdsLT (mem_ball_zero_iff.mp hz)] with r hr
  have hr0 := (norm_nonneg z).trans_lt hr.1
  have p := shrink_pre hr0 hr.2
  obtain ⟨hx,he⟩ := shrink_inv hr.1
  have H := (m.extended hr0 hr.2).boundary (p.bound m b) u hu _ hx
  have hZ := p.maps hx
  change _ * ‖schwarzian ((fun x => h x + u*g x) ∘ shrink r) (z/(r:ℂ))‖ ≤ 2 at H
  rw [schwarzian_comp (f := fun x => h x + u*g x)
    ((m.hh _ hZ).add (analyticAt_const.mul (m.hg _ hZ))) (p.an _ hx) (m.shear hu hZ),
    p.zero _ hx, add_zero, norm_mul, norm_pow, he, shrink_deriv, norm_real, Real.norm_eq_abs,
    abs_of_pos hr0] at H
  unfold shearS
  linarith

theorem orient {h g : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h D) (hg : AnalyticOnNhd ℂ g D)
    (hd : ∀ z ∈ D, ‖deriv h z‖ ≠ ‖deriv g z‖) (hp : ‖deriv g 0‖ < ‖deriv h 0‖) :
    Good h g := by
  have he (z : ℂ) (hz : z ∈ D) : ‖deriv g z‖ < ‖deriv h z‖ := by
    by_contra! hn
    obtain ⟨x,hx,hxe⟩ := (convex_ball (0:ℂ) 1).isPreconnected.intermediate_value₂ hz origin
      hh.deriv.continuousOn.norm hg.deriv.continuousOn.norm hn hp.le
    exact hd x hx hxe
  have hn (z : ℂ) (hz : z ∈ D) := (norm_nonneg _).trans_lt (he z hz)
  refine ⟨hh,hg,fun z hz => norm_pos_iff.mp (hn z hz), fun z hz => ?_⟩
  rw [dil, norm_div, div_lt_one (hn z hz)]
  exact he z hz

theorem boundary_estimate : BoundaryEstimate := by
  intro h g hh hg hd hs u hu z hz
  have hc : ENNReal.ofReal (1/1000) = 1/1000 := by norm_num [ENNReal.ofReal_div_of_pos]
  rw [← hc, harmonicSchwarzianNorm_ball_le_iff (by norm_num)] at hs
  rcases lt_or_gt_of_ne (hd 0 origin) with hneg | hpos
  · have m := orient hg hh (fun x hx => (hd x hx).symm) hneg
    have he : mapping g h = fun x => conj (mapping h g x) := by
      ext1 x
      simp [mapping, add_comm]
    have b : bounded g h (1/1000) := by
      intro x hx
      rw [he, harmonicSchwarzian_conj_comp]
      exact hs x hx
    have H := m.boundary b (conj u) (by simpa) z hz
    have hu' : u*conj u = 1 := by rw [mul_conj, normSq_eq_norm_sq, hu]; norm_num
    have eq : (fun x => h x + u*g x) = fun x => u*(g x + conj u*h x)+0 := by
      ext1 x
      rw [mul_add, ← mul_assoc, hu', one_mul, add_zero, add_comm]
    rw [eq, schwarzian_const_mul_add (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))]
    exact H
  exact (orient hh hg hd hpos).boundary hs u hu z hz

end Harmonic
