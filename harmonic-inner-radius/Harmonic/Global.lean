module

public import Harmonic.Normal

@[expose] public section
open Complex Metric Filter Set Topology
open scoped ENNReal
noncomputable section
namespace Harmonic

variable {h g : ℂ → ℂ} {L : ℝ}

theorem Good.pointwise_quartic (m : Good h g) (hl : 0 ≤ L)
    (b : harmonicSchwarzianNorm (mapping h g) D ≤ ENNReal.ofReal L)
    {z : ℂ} (hz : z ∈ D) :
    1323/12800 * speed h g z ^ 4 ≤ L := by
  have ht := ((scale_limit z).mul_const ‖deriv (dil h g) z‖).div_const (1-‖dil h g z‖^2)
  apply le_of_tendsto ((ht.pow 4).const_mul (1323/12800))
  filter_upwards [Ioo_mem_nhdsLT (mem_ball_zero_iff.mp hz)] with r hr
  have hr0 := (norm_nonneg z).trans_lt hr.1
  have e := m.extended hr0 hr.2
  have hs := (shrink_pre hr0 hr.2).bound m ((harmonicSchwarzianNorm_ball_le_iff hl).mp b)
  obtain ⟨M,_,_,hm,hq⟩ := e.maximum hs hl
  have hx := (shrink_inv hr.1).1
  have H := pow_le_pow_left₀ (e.good.speed_nn hx) (hm _ hx) 4
  rw [m.speed_shrink hr0 hr.2 hr.1] at H
  exact le_trans (mul_le_mul_of_nonneg_left H (by norm_num)) hq

/-- The hyperbolic norm of the dilatation, without requiring attainment. -/
def speedNorm (h g : ℂ → ℂ) := sSup (speed h g '' D)

theorem Good.global_quartic (m : Good h g) (hl : 0 ≤ L)
    (b : harmonicSchwarzianNorm (mapping h g) D ≤ ENNReal.ofReal L) :
    1323/12800 * speedNorm h g ^ 4 ≤ L := by
  let t := (12800/1323*L)^((↑(4:ℕ) : ℝ)⁻¹)
  have he : t^4 = 12800/1323*L := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have hu : t ∈ upperBounds (speed h g '' D) := by
    rintro _ ⟨z,hz,rfl⟩
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by unfold t; positivity)
    rw [he]
    linarith [m.pointwise_quartic hl b hz]
  have hx : speed h g 0 ∈ speed h g '' D := ⟨0,origin,rfl⟩
  have hn : 0 ≤ speedNorm h g := (m.speed_nn origin).trans (le_csSup ⟨t,hu⟩ hx)
  have ht : speedNorm h g ≤ t := csSup_le ⟨_,hx⟩ hu
  linarith [pow_le_pow_left₀ hn ht 4]

/-- Every unimodular analytic shear is injective. -/
theorem Good.stable (m : Good h g) (b : harmonicSchwarzianNorm (mapping h g) D ≤ 1/1000)
    {u : ℂ} (hu : ‖u‖ = 1) : InjOn (fun z => h z + u*g z) D := by
  apply injOn_of_schwarzianNorm_le_two
  · exact (m.hh.add (analyticOnNhd_const.mul m.hg)).differentiableOn
  · exact fun _ hz => m.shear hu hz
  have hc : ENNReal.ofReal (1/1000) = 1/1000 := by norm_num [ENNReal.ofReal_div_of_pos]
  rw [← hc, harmonicSchwarzianNorm_ball_le_iff (by norm_num)] at b
  simpa using (schwarzianNorm_ball_le_iff (by norm_num : (0:ℝ) ≤ 2)).mpr
    (m.boundary b u hu)

end Harmonic
