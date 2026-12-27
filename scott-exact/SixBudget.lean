module

public import ClockData

@[expose] public section

open Set Filter Topology
noncomputable section
namespace TwoColours.Six

def tau (v : ℝ) := if v < 12/25 then
    (624/625:ℝ)^6 + ((24/25:ℝ)*(624/625)^5)*(v-12/25)
  else (4*v*(1-v))^6

def dt (v : ℝ) := if v < 12/25 then (24/25:ℝ)*(624/625)^5
  else 24*(1-2*v)*(4*v*(1-v))^5

theorem tau_cont : ContinuousOn tau (Ico 0 1) := by
  unfold tau
  apply ContinuousOn.if
  · intro x hx
    have h : x ∈ frontier (Iio (12/25:ℝ)) := hx.2
    rw [frontier_Iio,mem_singleton_iff] at h
    subst x
    norm_num
  · fun_prop
  · fun_prop

theorem tau_mem {v : ℝ} (hv : v ∈ Ico (0:ℝ) 1) : tau v ∈ Ioc (0:ℝ) 1 := by
  unfold tau
  split
  next h => constructor <;> linarith [hv.1]
  next h =>
    have h0 : 0 < v := by linarith
    have hb := sub_pos.mpr hv.2
    exact ⟨by positivity, pow_le_one₀ (by positivity) (by nlinarith [sq_nonneg (1-2*v)])⟩

private lemma line_deriv (v : ℝ) :
    HasDerivAt (fun x : ℝ => (624/625:ℝ)^6 + ((24/25:ℝ)*(624/625)^5)*(x-12/25))
      ((24/25:ℝ)*(624/625)^5) v := by
  refine ((((hasDerivAt_id' v).sub_const (12/25)).const_mul _).const_add _).congr_deriv ?_
  ring

private lemma curve_deriv (v : ℝ) :
    HasDerivAt (fun x : ℝ => (4*x*(1-x))^6) (24*(1-2*v)*(4*v*(1-v))^5) v := by
  have hi := hasDerivAt_id' v
  refine ((((hi.const_mul 4).mul (hi.const_sub 1)).pow 6)).congr_deriv ?_
  simp only [Pi.mul_apply]
  ring

theorem tau_deriv {v : ℝ} (_hv : v ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt tau (dt v) (Ioi v) v := by
  unfold dt
  split
  next h =>
    refine (line_deriv v).hasDerivWithinAt.congr_of_eventuallyEq ?_ (ite_eq_left h)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with x hx
    exact ite_eq_left hx
  next h =>
    refine (curve_deriv v).hasDerivWithinAt.congr_of_eventuallyEq ?_ (ite_eq_right h)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ite_eq_right (not_lt.mpr ((le_of_not_gt h).trans (le_of_lt hx)))

/-- The curve is concave from 7/20 up to the join. -/
private lemma slope_lower {v : ℝ} (ha : 7/20 ≤ v) (hb : v ≤ 12/25) :
    (24/25:ℝ)*(624/625)^5 ≤ 24*(1-2*v)*(4*v*(1-v))^5 := by
  let g := fun x : ℝ => 24*(1-2*x)*(4*x*(1-x))^5
  have hd (x : ℝ) : HasDerivAt g
      (48*(11*(1-2*x)^2-1)*(4*x*(1-x))^4) x := by
    have hi := hasDerivAt_id' x
    refine ((((hi.const_mul 2).const_sub 1).const_mul 24).mul
      (((hi.const_mul 4).mul (hi.const_sub 1)).pow 5)).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply]
    ring
  have he : g (12/25) = (24/25:ℝ)*(624/625)^5 := by norm_num [g]
  rw [← he]
  refine fall (g := g) hb (by unfold g; fun_prop)
    (fun x _ => (hd x).hasDerivWithinAt) ?_
  intro x hx
  refine mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (by norm_num) ?_) (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr (ha.trans hx.1.le)) (sub_nonneg.mpr hx.2.le),hx.1,ha]

theorem tau_budget {v : ℝ} (hv : v ∈ Ico (0:ℝ) 1) : (4*v*(1-v))^6 ≤ tau v := by
  unfold tau
  split
  next hb =>
    have ha := hv.1
    have hc := sub_pos.mpr hv.2
    rcases le_or_gt v (3/10) with h|h
    · apply le_trans (pow_le_pow_left₀ (by positivity) (show 4*v*(1-v) ≤ 21/25 by
        nlinarith [sq_nonneg (v-3/10)]) 6)
      linarith
    rcases le_or_gt v (7/20) with h'|h'
    · apply le_trans (pow_le_pow_left₀ (by positivity) (show 4*v*(1-v) ≤ 91/100 by
        nlinarith [sq_nonneg (v-7/20)]) 6)
      linarith
    have hf := fall hb.le (by fun_prop)
      (fun x _ => ((line_deriv x).sub (curve_deriv x)).hasDerivWithinAt)
      (fun x hx => sub_nonpos.mpr (slope_lower (h'.le.trans hx.1.le) hx.2.le))
    simp only [Pi.sub_apply] at hf
    linarith
  next => exact le_rfl

end TwoColours.Six
