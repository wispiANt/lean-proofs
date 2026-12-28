module

public import Joined.Recover.LocalSlopePrecision
public import Joined.Recover.LocalWindowSetup

@[expose] public section

open Filter Finset
open scoped Topology

namespace Window.Recover

set_option maxHeartbeats 1100000 in
/-- The upper part of the slope asymptotic in (10.2), uniform in the cut. -/
theorem eventually_local_slope_upper (s : Sequence) (hb : s.Base) (hd : DeviationRegime s)
    (ρ : ℕ → ℝ) (hρ : LocalWidthScale s ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ J, InLocalWindow (s.params i) (ρ i) J →
      centeredRankSlope (Split.pure (s.params i) J) ≤ (2+ε)*(s.params i).ϑ := by
  let η := min (1/16 : ℝ) (ε/100)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₁ : η ≤ 1/16 := min_le_left _ _
  have hη₂ : η ≤ ε/100 := min_le_right _ _
  have hR := hb.2.1.eventually (eventually_ge_atTop (⌈1/η+3⌉₊))
  filter_upwards [eventually_local_rank_setup s hb hd ρ hρ 1 (by norm_num),
    (width_deviation_scale s hb hd).2.1.eventually_lt_const hη,
    hρ.1.eventually_lt_const hη,hR,width_eventually_geometry s hb hd]
    with i hset hθ hρ' hr hgeo J hJ
  let a := s.params i
  let b := Split.pure a J
  let v := a.ϑ
  change v < η at hθ
  obtain ⟨_,_,hv,hsetup⟩ := hset
  have hbJ := hsetup J hJ
  have ha : a.Valid := (hb.1 i).1
  have hu : 0 ≤ a.u := (hb.1 i).2.2.1
  have hdpos : 0 < a.d := hbJ.inside_pos.trans_le hbJ.inside_le
  have hρ'₀ : 0 ≤ ρ i := by
    have hw : 0 < a.w := by
      rw [(width_center_identities a ha hu hdpos).2.2.2.2.1]
      exact div_pos (by exact_mod_cast ha.2.1) hv
    by_contra! hn
    exact (not_lt_of_ge (abs_nonneg _)) (hJ.2.trans_lt (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by norm_num) hn) hw))
  have ⟨_,_,hα,hβ,_,_⟩ := local_width_geometry a ha hu hdpos J hbJ.inside_le
    (ρ i) hρ'₀ (by linarith only [hρ',hη₁]) hJ.2
  have hα₀ : 0 ≤ b.α := (by positivity : 0 ≤ 3*v/4).trans hbJ.α_lower
  have hβ₀ : 0 ≤ b.β := (by positivity : 0 ≤ 3*v/4).trans hbJ.β_lower
  have hα₁ : b.α ≤ (1+4*η)*v := by
    apply (div_le_iff₀ hv).mp
    linarith only [(abs_le.mp hα).2,hρ']
  have hβ₁ : b.β ≤ (1+4*η)*v := by
    apply (div_le_iff₀ hv).mp
    linarith only [(abs_le.mp hβ).2,hρ']
  have hα₂ : b.α ≤ 2*v := hα₁.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hη₁] : 1+4*η ≤ 2) hv.le)
  have hβ₂ : b.β ≤ 2*v := hβ₁.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hη₁] : 1+4*η ≤ 2) hv.le)
  have hr' : 1/η+3 ≤ (a.r : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hr)
  have hInv : 0 < 1/η := by positivity
  have hden : 1/η ≤ (a.r : ℝ)-1-b.β := by
    linarith only [hr',hβ₂,hθ,hη₁]
  have hRp : 2 ≤ a.r := by
    exact_mod_cast (show (2 : ℝ) ≤ a.r by linarith only [hr',hInv])
  have h := rank_slope_upper_error b hRp hbJ.inside_pos hbJ.inside_lt hbJ.outside_pos
      hbJ.outside_lt hα₀ (by linarith only [hα₂,hθ,hη₁]) hβ₀ (hInv.trans_le hden)
  have hE₁ : 2*b.α^2 ≤ 8*η*v := by
    have hh := mul_le_mul hα₂ hα₂ hα₀ (by positivity : 0 ≤ 2*v)
    have hhv := mul_le_mul_of_nonneg_right hθ.le hv.le
    nlinarith only [hh,hhv]
  have hE₂ : (b.α+b.β)/((a.r : ℝ)-1-b.β) ≤ 4*η*v := by
    apply (div_le_iff₀ (hInv.trans_le hden)).mpr
    have hh := mul_le_mul_of_nonneg_left hden (show 0 ≤ 4*η*v by positivity)
    rw [show 4*η*v*(1/η)=4*v by field_simp [hη.ne']] at hh
    linarith only [hh,hα₂,hβ₂]
  have hE₃ : (20*η)*v ≤ ε*v := mul_le_mul_of_nonneg_right
    (by linarith only [hη₂,hε]) hv.le
  nlinarith only [h,hα₁,hβ₁,hE₁,hE₂,hE₃]

end Window.Recover
