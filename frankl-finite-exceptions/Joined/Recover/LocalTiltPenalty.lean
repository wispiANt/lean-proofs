module

public import Joined.Recover.RankTiltControl
public import Joined.Recover.TiltEndpointError
public import Joined.Recover.TiltRankDenominator

@[expose] public section

open Filter Finset
open scoped Topology

namespace Window.Recover

set_option maxHeartbeats 1400000 in
/-- Uniform finite tilt constants on the local-width window. The
endpoint upper bounds are absorbed by the curvature term. -/
theorem eventually_tilt_profile_penalty (s : Sequence) (hb : s.Base) (hd : DeviationRegime s)
    (ρ : ℕ → ℝ) (hρp : ∀ i, 0 < ρ i) (hρ : LocalWidthScale s ρ) :
    ∀ᶠ i in atTop, ∀ J, InLocalWindow (s.params i) (ρ i) J →
      let a := s.params i
      let b := Split.pure a J
      let L := centeredRankSlope b
      3*a.ϑ^2 ≤ (1-b.α)*L^2*Real.exp (min 0 L) ∧
      3*a.ϑ^2 ≤ (1+b.β)*(-L)^2*Real.exp (min 0 (-L)) ∧
      tiltIncrement (1-b.α) L 1 ≤ 3*a.ϑ^2/8 ∧
      tiltIncrement (1+b.β) (-L) 1 ≤ 3*a.ϑ^2/8 := by
  filter_upwards [eventually_local_rank_setup s hb hd ρ hρ 1 (by norm_num),
    eventually_rank_denominator_lower s hb hd ρ hρp hρ (by norm_num : (0 : ℝ) < 1/20),
    hb.2.1.eventually (eventually_ge_atTop 4002),
    (width_deviation_scale s hb hd).2.1.eventually_lt_const (by norm_num : (0 : ℝ) < 1/1000),
    hρ.1.eventually_lt_const (by norm_num : (0 : ℝ) < 1/1000)]
    with i hSetup hLower hr hSmall hρi J hJ
  let a := s.params i
  let b := Split.pure a J
  let v := a.ϑ
  let L := centeredRankSlope b
  let α := b.α
  let β := b.β
  let y := (α+β)/((a.r : ℝ)-1-β)
  change v < 1/1000 at hSmall
  change 4002 ≤ a.r at hr
  obtain ⟨_,_,hv,hsetup⟩ := hSetup
  change 0 < v at hv
  have hs := hsetup J hJ
  have ha : a.Valid := (hb.1 i).1
  have hu : 0 ≤ a.u := (hb.1 i).2.2.1
  have hdpos := hs.inside_pos.trans_le hs.inside_le
  have ⟨_,_,ha₁,hb₁,_,_⟩ := local_width_geometry a ha hu hdpos J hs.inside_le (ρ i)
    (hρp i).le (by linarith only [hρi]) (by simpa only [Nat.cast_ofNat] using hJ.2)
  have hα₀ : 0 ≤ α := (by positivity : 0 ≤ 3*v/4).trans hs.α_lower
  have hβ₀ : 0 ≤ β := (by positivity : 0 ≤ 3*v/4).trans hs.β_lower
  have haAbs : |α-v| ≤ 4*ρ i*v := by
    have he : α/v-1=(α-v)/v := by field_simp [hv.ne']
    have h : |α/v-1| ≤ 4*ρ i := ha₁
    rwa [he,abs_div,abs_of_pos hv,div_le_iff₀ hv] at h
  have hbAbs : |β-v| ≤ 4*ρ i*v := by
    have he : β/v-1=(β-v)/v := by field_simp [hv.ne']
    have h : |β/v-1| ≤ 4*ρ i := hb₁
    rwa [he,abs_div,abs_of_pos hv,div_le_iff₀ hv] at h
  have hρv := mul_le_mul_of_nonneg_right hρi.le hv.le
  have hαU : α ≤ 2*v := by nlinarith only [(le_abs_self _).trans haAbs,hρv,hv]
  have hβU : β ≤ 2*v := by nlinarith only [(le_abs_self _).trans hbAbs,hρv,hv]
  have hα' : α ≤ 1/2 := by linarith only [hαU,hSmall]
  have hβ' : β ≤ 1/2 := by linarith only [hβU,hSmall]
  have hrR : (4002 : ℝ) ≤ a.r := by exact_mod_cast hr
  have hden : 4000 ≤ (a.r : ℝ)-1-β := by linarith only [hrR,hβ']
  have hy : 0 ≤ y := div_nonneg (add_nonneg hα₀ hβ₀) (by linarith only [hden])
  have hyU : y ≤ v/1000 := by
    apply (div_le_iff₀ (show 0 < (a.r : ℝ)-1-β by linarith only [hden])).mpr
    have h := mul_le_mul_of_nonneg_left hden (show 0 ≤ v/1000 by positivity)
    linarith only [h,hαU,hβU]
  have hLp : 0 ≤ L := hv.le.trans hs.slope_lower
  have hLU : L ≤ 3*v := hs.slope_upper
  have hLL : (2-1/20 : ℝ)*v ≤ L := by
    have he := Real.add_one_le_exp (-L)
    exact (hLower J hJ).trans (by linarith only [he])
  have hLs : (2-1/20 : ℝ)^2*v^2 ≤ L^2 := by
    have hp := mul_le_mul hLL hLL (show 0 ≤ (2-1/20 : ℝ)*v by positivity) hLp
    nlinarith only [hp]
  have hC₁ : 3*v^2 ≤ (1-α)*L^2*Real.exp (min 0 L) := by
    rw [min_eq_left hLp,Real.exp_zero,mul_one]
    have hh := mul_le_mul (show (9/10 : ℝ) ≤ 1-α by linarith only [hαU,hSmall])
      hLs (by positivity : 0 ≤ (2-1/20 : ℝ)^2*v^2) (by linarith only [hα'])
    nlinarith only [hh,sq_nonneg v]
  have hC₂ : 3*v^2 ≤ (1+β)*(-L)^2*Real.exp (min 0 (-L)) := by
    rw [min_eq_right (neg_nonpos.mpr hLp),neg_sq]
    have hh : (9/10 : ℝ) ≤ Real.exp (-L) := by
      linarith only [Real.add_one_le_exp (-L),hLU,hSmall]
    have hh' := mul_le_mul hLs hh (by norm_num : (0 : ℝ) ≤ 9/10) (sq_nonneg L)
    have hh'' := mul_le_mul_of_nonneg_right (show 1 ≤ 1+β by linarith only [hβ₀])
      (show 0 ≤ L^2*Real.exp (-L) by positivity)
    nlinarith only [hh',hh'',sq_nonneg v]
  refine ⟨hC₁,hC₂,?_⟩
  have hE := tilt_endpoint_error b (by omega) hs.inside_pos hs.inside_lt hs.outside_pos
    hs.outside_lt hα₀ hα' hβ₀ hβ' (by linarith only [hden])
  dsimp only at hE
  let E := |β^2-α^2|/2+2*(α^3+β^3)+β*y+y^2
  change |tiltIncrement (1-α) L 1| ≤ E ∧
    tiltIncrement (1+β) (-L) 1 ≤ E+y*(α+β+y) at hE
  have hDiff : |β-α| ≤ 8*ρ i*v := by
    have hh := abs_sub_le β v α
    rw [abs_sub_comm v α] at hh
    exact hh.trans ((add_le_add hbAbs haAbs).trans_eq (by ring))
  have hSq : |β^2-α^2| ≤ (32/1000 : ℝ)*v^2 := by
    rw [show β^2-α^2=(β-α)*(β+α) by ring,abs_mul,abs_of_nonneg (add_nonneg hβ₀ hα₀)]
    have h := mul_le_mul (hDiff.trans (by nlinarith only [hρv])) (show β+α ≤ 4*v by
      linarith only [hβU,hαU]) (add_nonneg hβ₀ hα₀) (by positivity : 0 ≤ (8/1000 : ℝ)*v)
    nlinarith only [h]
  have hCub (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 2*v) : x^3 ≤ (8/1000 : ℝ)*v^2 := by
    have h := pow_le_pow_left₀ hx hx' 3
    have hh := mul_le_mul_of_nonneg_right hSmall.le (sq_nonneg v)
    nlinarith only [h,hh]
  have hBy := mul_le_mul hβU hyU hy (show 0 ≤ 2*v by positivity)
  have hyy := mul_le_mul hyU hyU hy (by positivity : 0 ≤ v/1000)
  have hCross := mul_le_mul hyU (show α+β+y ≤ (4+1/1000)*v by linarith only [hαU,hβU,hyU])
    (by positivity : 0 ≤ α+β+y) (by positivity : 0 ≤ v/1000)
  have hBnd : E+y*(α+β+y) ≤ 3*v^2/8 := by
    unfold E
    nlinarith only [hSq,hCub α hα₀ hαU,hCub β hβ₀ hβU,hBy,hyy,hCross,sq_nonneg v]
  change tiltIncrement (1-α) L 1 ≤ 3*v^2/8 ∧ tiltIncrement (1+β) (-L) 1 ≤ 3*v^2/8
  refine ⟨(le_abs_self _).trans (hE.1.trans ?_),hE.2.trans hBnd⟩
  have he : 0 ≤ y*(α+β+y) := by positivity
  linarith only [he,hBnd]

end Window.Recover
