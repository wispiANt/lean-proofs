module

public import Joined.Recover.LocalSlopeLimit

@[expose] public section

open Filter
open scoped Topology

namespace Window.Recover

/-- The lower slope error from the logarithm at the outside density. -/
theorem rank_slope_lower_error {a : Parameters} (b : Split a)
    (hr : 0 < a.r) (hk : 0 < b.K) (hk' : b.K < b.m) (hg : 0 < b.g) (hg' : b.g < b.N)
    (hα : 0 ≤ b.α) (hα' : b.α < 1) (hβ : 0 ≤ b.β)
    (hden : 0 < (a.r : ℝ)-1-b.β) :
    b.α+b.β-b.β^2 ≤ centeredRankSlope b := by
  let α := b.α
  let β := b.β
  let y := (α+β)/((a.r : ℝ)-1-β)
  have hp : 0 < 1-α := by linarith only [hα']
  have hy : 0 ≤ y := div_nonneg (add_nonneg hα hβ) hden.le
  have hS : centeredRankSlope b = Real.log (1+β)-Real.log (1-α)+Real.log (1+y) := by
    rw [rank_slope_identity b hr hk hk' hg hg']
    change Real.log ((1+β)/(1-α))+Real.log (1+y) = _
    rw [Real.log_div (by positivity) hp.ne']
  have hαL : α ≤ -Real.log (1-α) := by
    have h := Real.log_le_sub_one_of_pos hp
    linarith only [h]
  have hβL : β-β^2 ≤ Real.log (1+β) := by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg hβ)
    rw [le_div_iff₀ (show 0 < β+2 by positivity)]
    nlinarith only [mul_nonneg hβ (sq_nonneg β),sq_nonneg β]
  have hyL : 0 ≤ Real.log (1+y) := Real.log_nonneg (by linarith only [hy])
  change α+β-β^2 ≤ _
  rw [hS]
  linarith only [hαL,hβL,hyL]

set_option maxHeartbeats 1250000 in
/-- The denominator of the rank geometric sum has the sharp lower
asymptotic uniformly throughout the local width window. -/
theorem eventually_rank_denominator_lower (s : Sequence) (hb : s.Base)
    (hd : DeviationRegime s) (ρ : ℕ → ℝ) (hρp : ∀ i, 0 < ρ i)
    (hρ : LocalWidthScale s ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ J, InLocalWindow (s.params i) (ρ i) J →
      (2-ε)*(s.params i).ϑ ≤
        1-Real.exp (-centeredRankSlope (Split.pure (s.params i) J)) := by
  let η := min (1/16 : ℝ) (ε/100)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₁ : η ≤ 1/16 := min_le_left _ _
  have hη₂ : η ≤ ε/100 := min_le_right _ _
  have hR := hb.2.1.eventually (eventually_ge_atTop 16)
  filter_upwards [eventually_local_rank_setup s hb hd ρ hρ 1 (by norm_num),
     hR,(width_deviation_scale s hb hd).2.1.eventually_lt_const hη,
     hρ.1.eventually_lt_const hη] with i hSetup hr hvs hρi J hJ
  let a := s.params i
  let b := Split.pure a J
  let v := a.ϑ
  let L := centeredRankSlope b
  change 16 ≤ a.r at hr
  change v < η at hvs
  obtain ⟨_,_,hv,hSetup⟩ := hSetup
  change 0 < v at hv
  have h := hSetup J hJ
  have ha : a.Valid := (hb.1 i).1
  have hu : 0 ≤ a.u := (hb.1 i).2.2.1
  have hdpos := h.inside_pos.trans_le h.inside_le
  have ⟨_,_,ha₁,hb₁,_,_⟩ := local_width_geometry a ha hu hdpos J h.inside_le (ρ i)
    (hρp i).le (by linarith only [hρi,hη₁]) (by simpa only [Nat.cast_ofNat] using hJ.2)
  have hα₀ : 0 ≤ b.α := (by positivity : 0 ≤ 3*v/4).trans h.α_lower
  have hβ₀ : 0 ≤ b.β := (by positivity : 0 ≤ 3*v/4).trans h.β_lower
  have hαU : b.α ≤ 2*v := by
    apply (div_le_iff₀ hv).mp
    linarith only [(abs_le.mp ha₁).2,hρi,hη₁]
  have hβU : b.β ≤ 2*v := by
    apply (div_le_iff₀ hv).mp
    linarith only [(abs_le.mp hb₁).2,hρi,hη₁]
  have hαL : (1-4*η)*v ≤ b.α := by
    apply (le_div_iff₀ hv).mp
    linarith only [(abs_le.mp ha₁).1,hρi]
  have hβL : (1-4*η)*v ≤ b.β := by
    apply (le_div_iff₀ hv).mp
    linarith only [(abs_le.mp hb₁).1,hρi]
  have hrR : (16 : ℝ) ≤ a.r := by exact_mod_cast hr
  have hLlow := rank_slope_lower_error b (by omega) h.inside_pos h.inside_lt
    h.outside_pos h.outside_lt hα₀ (by linarith only [hαU,hvs,hη₁]) hβ₀
    (by linarith only [hrR,hβU,hvs,hη₁])
  change _ ≤ L at hLlow
  have hLp : 0 ≤ L := hv.le.trans h.slope_lower
  have hL' : L ≤ 3*v := h.slope_upper
  have hLsmall : |-L| ≤ 1 := by
    rw [abs_neg,abs_of_nonneg hLp]
    linarith only [hL',hvs,hη₁]
  have hErr := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hLsmall)
  have hV := mul_le_mul_of_nonneg_right hvs.le hv.le
  have hβErr := mul_le_mul hβU hβU hβ₀ (by positivity : 0 ≤ 2*v)
  have hLErr := mul_le_mul hL' hL' hLp (by positivity : 0 ≤ 3*v)
  have hηv := mul_le_mul_of_nonneg_right hη₂ hv.le
  change (2-ε)*v ≤ 1-Real.exp (-L)
  nlinarith only [hLlow,hαL,hβL,hErr,hV,hβErr,hLErr,hηv]

end Window.Recover
