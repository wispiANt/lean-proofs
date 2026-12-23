module

public import Harmonic.Family
public import PaperLib.Analysis.Complex.UnivalentDistortion.Nehari
public import PaperLib.Analysis.HarmonicMapping.Schwarzian

@[expose] public section

open Metric Complex Set Filter Topology
open scoped ComplexConjugate ENNReal NNReal
noncomputable section
namespace Harmonic

/-- A harmonic collision gives a collision of some boundary shear. -/
theorem collision {h g : ℂ → ℂ} {x y : ℂ} (he : mapping h g x = mapping h g y) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ h x + u*g x = h y + u*g y := by
  unfold mapping at he
  by_cases hd : g x = g y
  · exact ⟨1, norm_one, by rw [hd] at he ⊢; exact congrArg (· + 1*g y) (add_right_cancel he)⟩
  have hn := sub_ne_zero.mpr hd
  have H : h y - h x = conj (g x - g y) := by rw [map_sub]; linear_combination -he
  refine ⟨(h y - h x)/(g x - g y), ?_, ?_⟩
  · rw [norm_div, H, norm_conj, div_self (norm_ne_zero_iff.mpr hn)]
  field_simp
  ring

/-- The geometric estimate is stated for both orientations.
Only boundary shears occur, so their derivatives cannot vanish in either case. -/
def BoundaryEstimate : Prop :=
  ∀ h g : ℂ → ℂ, AnalyticOnNhd ℂ h (ball 0 1) → AnalyticOnNhd ℂ g (ball 0 1) →
    (∀ z ∈ ball (0 : ℂ) 1, ‖deriv h z‖ ≠ ‖deriv g z‖) →
    harmonicSchwarzianNorm (mapping h g) (ball 0 1) ≤ 1/1000 →
    ∀ u : ℂ, ‖u‖ = 1 → ∀ z ∈ ball (0 : ℂ) 1,
      (1-‖z‖^2)^2 * ‖TauCeti.schwarzian (fun w => h w + u*g w) z‖ ≤ 2

theorem radius_of_boundaryEstimate (H : BoundaryEstimate) :
    (1 / 1000 : ℝ≥0∞) ≤ harmonicInnerRadius (ball (0 : ℂ) 1) := by
  let c : ℝ≥0 := 1 / 1000
  have hc : (c : ℝ≥0∞) = 1 / 1000 := by norm_num [c, ENNReal.coe_div]
  rw [← hc, harmonicInnerRadius_def]
  refine le_iSup₂_of_le c ?_ le_rfl
  intro f hf hu hs
  obtain ⟨h,g,hh,hg,_,he⟩ := exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf
  have hev (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : f =ᶠ[𝓝 z] mapping h g :=
    eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) he
  have hd (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : ‖deriv h z‖ ≠ ‖deriv g z‖ := by
    intro e
    apply (isLocallyUnivalentOn_iff_forall_complexJacobian_ne_zero hf).mp hu z hz
    rw [complexJacobian_apply, (hev z hz).planarWirtingerDeriv,
      (hev z hz).planarWirtingerDerivBar]
    unfold mapping
    rw [planarWirtingerDeriv_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt,
      planarWirtingerDerivBar_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt,
      norm_conj, e, sub_self]
  have hs' : harmonicSchwarzianNorm (mapping h g) (ball 0 1) ≤ 1/1000 := by
    have e : ENNReal.ofReal (1/1000) = 1/1000 := by norm_num [ENNReal.ofReal_div_of_pos]
    rw [hc, ← e, harmonicSchwarzianNorm_ball_le_iff (by norm_num)] at hs
    rw [← e, harmonicSchwarzianNorm_ball_le_iff (by norm_num)]
    intro z hz
    rw [← harmonicSchwarzian_congr (hev z hz)]
    exact hs z hz
  intro x hx y hy hxy
  obtain ⟨u, hu', he'⟩ := collision ((hev x hx).eq_of_nhds.symm.trans
    (hxy.trans (hev y hy).eq_of_nhds))
  apply injOn_of_schwarzianNorm_le_two (f := fun w => h w + u*g w) _ _ _ hx hy he'
  · exact (hh.add (analyticOnNhd_const.mul hg)).differentiableOn
  · intro z hz hz0
    rw [deriv_fun_add (hh z hz).differentiableAt ((hg z hz).differentiableAt.const_mul _),
      deriv_const_mul _ (hg z hz).differentiableAt] at hz0
    apply hd z hz
    rw [eq_neg_of_add_eq_zero_left hz0, norm_neg, norm_mul, hu', one_mul]
  · simpa using (schwarzianNorm_ball_le_iff (by norm_num : (0 : ℝ) ≤ 2)).mpr
      (H h g hh hg hd hs' u hu')

end Harmonic
