module

public import BuildClock

@[expose] public section

open Set Real Filter Topology TwoColours
noncomputable section
namespace AllColours.Large.Parameters
variable {r : ℕ} {a b L p : ℝ} (P : Parameters r a b L)

lemma slope_eq (p : ℝ) :
    slopes P.clock a b L p = growth r a b L p +
      (↑(r-1:ℕ):ℝ)*stepH (edge r a b L) p*P.clock.h p^(r-1)/P.clock.β p := by
  by_cases h : p < edge r a b L
  · simp [slopes,growth,speed,stepH,h]
  · have ha := not_lt.mpr (P.ae.trans (le_of_not_gt h))
    have he : P.clock.h p = p := max_eq_right (le_of_not_gt h)
    simp [slopes,growth,speed,stepH,h,ha,he]

lemma mass : Mass P.clock (fun v => P.clock.β v * slopes P.clock a b L v / v) := by
  constructor
  · intro v hv
    have hb := P.bp hv
    have h0 := hv.1
    have hd : HasDerivWithinAt P.clock.β (-(P.clock.β v*growth r a b L v/v)) (Ioi v) v := by
      change HasDerivWithinAt (fun x => 1/B r a b L x) (-(1/B r a b L v * _ / _)) _ _
      simp only [one_div]
      refine ((P.bd hv).inv hb.ne').congr_deriv ?_
      field_simp
    have hβ : 0 < P.clock.β v := one_div_pos.mpr hb
    have hh : HasDerivWithinAt (fun x => P.clock.h x^(r-1))
        ((↑(r-1:ℕ):ℝ)*stepH (edge r a b L) v*P.clock.h v^(r-1)/v) (Ioi v) v :=
      flat_power_der _ _ h0 _
    refine ((hd.sub hh).neg).congr_deriv ?_
    rw [P.slope_eq]
    field_simp
    ring
  · intro v hv
    have hβ : 0 < P.clock.β v := one_div_pos.mpr (P.bp hv)
    have hh := P.clock.hpos (Ioo_subset_Icc_self hv)
    have := hv.1
    have := P.gp hv
    have hn : 0 ≤ stepH (edge r a b L) v := by unfold stepH; split <;> norm_num
    rw [P.slope_eq]
    positivity

lemma eta_der (hp : p ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt (eta P.clock) ((rates P.clock a b L).dη p) (Ioi p) p := by
  have hq := sub_pos.mpr hp.2
  have dh : HasDerivWithinAt P.clock.h (stepH (edge r a b L) p) (Ioi p) p := flatH_der _ _
  have hi := (hasDerivAt_id' p).hasDerivWithinAt (s := Ioi p)
  refine ((dh.sub hi).div (hi.const_sub 1) hq.ne').congr_deriv ?_
  simp only [Pi.sub_apply,rates,stepH,eta]
  split
  · field_simp
    ring
  next h =>
    rw [show P.clock.h p = p from max_eq_right (le_of_not_gt h)]
    ring

lemma eta_anti : AntitoneOn (eta P.clock) (Ico 0 1) := by
  intro x hx y hy h
  have he := P.toSplit.endpoint P.size P.sq
  change edge r a b L ≤ 67/100 at he
  rw [eta,eta,div_le_div_iff₀ (sub_pos.mpr hy.2) (sub_pos.mpr hx.2)]
  change (max (edge r a b L) y-y)*(1-x) ≤ (max (edge r a b L) x-x)*(1-y)
  rcases le_total y (edge r a b L) with hh|hh
  · rw [max_eq_left hh,max_eq_left (h.trans hh)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-edge r a b L by linarith)]
  · rw [max_eq_right hh,sub_self,zero_mul]
    exact mul_nonneg (sub_nonneg.mpr (le_max_right _ _)) (sub_pos.mpr hy.2).le

end AllColours.Large.Parameters
