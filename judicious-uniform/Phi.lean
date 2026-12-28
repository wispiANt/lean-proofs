module

public import Growth

@[expose] public section

open Set Real Filter Topology
noncomputable section
namespace TwoColours

/-- Section 7. The value at the join is common to both pieces.
The derivative at the join is taken from the right. -/
def phi (r : ℕ) (c lam v : ℝ) :=
  if v < (1-c)/2 then -(r:ℝ)*log (1-c^2) + lam*(1-2*v-c)
  else -(r:ℝ)*log (4*v*(1-v))

def phiP (r : ℕ) (c lam v : ℝ) :=
  if v < (1-c)/2 then -2*lam*v else r*(2*v-1)/(1-v)

variable (r : ℕ) {c lam v : ℝ}

theorem phi_cont (hc : c ∈ Ioo (0:ℝ) 1) (lam : ℝ) :
    ContinuousOn (phi r c lam) (Ico 0 1) := by
  unfold phi
  apply ContinuousOn.if
  · intro x hx
    have h : x ∈ frontier (Iio ((1-c)/2)) := hx.2
    rw [frontier_Iio,mem_singleton_iff] at h
    subst x
    rw [show 4*((1-c)/2)*(1-(1-c)/2) = 1-c^2 by ring,
      show 1-2*((1-c)/2)-c = 0 by ring,mul_zero,add_zero]
  · fun_prop
  · refine continuousOn_const.mul (ContinuousOn.log (by fun_prop) ?_)
    intro x hx
    have h : x ∈ closure {x : ℝ | ¬ x < (1-c)/2} := hx.2
    simp only [not_lt,show {x : ℝ | (1-c)/2 ≤ x} = Ici ((1-c)/2) from rfl,
      isClosed_Ici.closure_eq,mem_Ici] at h
    have hx' := sub_pos.mpr hx.1.2
    have hx0 : 0 < x := by linarith [hc.2]
    positivity

lemma phi_nonneg (hc : c ∈ Ioo (0:ℝ) 1) (hl : 0 ≤ lam) (hv : v ∈ Ico (0:ℝ) 1) :
    0 ≤ phi r c lam v := by
  unfold phi
  split
  next hj =>
    have hq : 0 < 1-c^2 := by nlinarith [hc.1,hc.2]
    have h1 := log_nonpos hq.le (sub_le_self _ (sq_nonneg _))
    exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos (by simp) h1)
      (mul_nonneg hl (by linarith))
  next =>
    have := hv.1
    have := sub_pos.mpr hv.2
    exact mul_nonneg_of_nonpos_of_nonpos (by simp)
      (log_nonpos (by positivity) (by nlinarith [sq_nonneg (1-2*v)]))

lemma phi_deriv (c lam : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt (phi r c lam) (phiP r c lam v / v) (Ioi v) v := by
  have hi := hasDerivAt_id' v
  have h0 := hv.1
  have h1 := sub_pos.mpr hv.2
  unfold phiP
  split
  next hj =>
    have hd := (((((hi.const_mul 2).const_sub 1).sub_const c).const_mul lam).const_add
      (-(r:ℝ)*log (1-c^2))).hasDerivWithinAt (s := Ioi v)
    refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_ (ite_eq_left hj)
    · field_simp
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hj)] with x hx
      exact ite_eq_left hx
  next hj =>
    have hd := ((((hi.const_mul 4).mul (hi.const_sub 1)).log
      (by simp only [Pi.mul_apply]; positivity)).const_mul (-(r:ℝ))).hasDerivWithinAt (s := Ioi v)
    refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_ (ite_eq_right hj)
    · simp only [Pi.mul_apply]
      field_simp
      ring
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact ite_eq_right (not_lt.mpr ((le_of_not_gt hj).trans (le_of_lt hx)))

lemma phi_upper (hc : c ∈ Ioo (0:ℝ) 1) (hl : lam ≤ 2*r*c/(1-c^2))
    (hv : v ∈ Ioo (0:ℝ) 1) :
    phi r c lam v ≤ -(r:ℝ)*log (4*v*(1-v)) := by
  unfold phi
  split
  next hj =>
    have hq : 0 < 1-c^2 := by nlinarith [hc.1,hc.2]
    have := hv.1
    have := sub_pos.mpr hv.2
    have hB : 0 < 4*v*(1-v) := by positivity
    have ht := log_le_sub_one_of_pos (div_pos hB hq)
    rw [log_div hB.ne' hq.ne'] at ht
    have hA : log (4*v*(1-v))-log (1-c^2) ≤ -2*c*(1-2*v-c)/(1-c^2) := by
      refine ht.trans ?_
      field_simp [hq.ne']
      nlinarith [sq_nonneg (1-2*v-c)]
    have hL := mul_le_mul_of_nonneg_right hl (show 0 ≤ 1-2*v-c by linarith)
    have hU := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg (α := ℝ) r)
    simp only [div_eq_mul_inv] at hL hU
    linarith only [hL,hU]
  next => exact le_rfl

theorem phi_budget (hc : c ∈ Ioo (0:ℝ) 1) (hl : lam ≤ 2*r*c/(1-c^2))
    (hv : v ∈ Ioo (0:ℝ) 1) :
    (4*v*(1-v))^r ≤ exp (-phi r c lam v) := by
  have := hv.1
  have := sub_pos.mpr hv.2
  have h := neg_le_neg (phi_upper r hc hl hv)
  rw [neg_mul,neg_neg] at h
  simpa only [exp_natCast_mul,exp_log (by positivity : 0 < 4*v*(1-v))] using exp_le_exp.mpr h

theorem phiP_left (hc : c ∈ Ioo (0:ℝ) 1) (hl : 0 ≤ lam) (hv : v ∈ Ioo (0:ℝ) (1/2)) :
    -(max lam (2*r*c/(1+c))) ≤ phiP r c lam v ∧ phiP r c lam v ≤ 0 := by
  have h0 := hv.1
  have h1 := hv.2
  have h2 := hc.1
  have h3 : 0 < 1-v := by linarith
  unfold phiP
  split
  next =>
    refine ⟨(neg_le_neg (le_max_left _ _)).trans ?_,?_⟩
    · nlinarith
    · nlinarith
  next hj =>
    refine ⟨(neg_le_neg (le_max_right _ _)).trans ?_,?_⟩
    · rw [← neg_div,div_le_div_iff₀ (by positivity) h3]
      have h : 0 ≤ c+2*v-1 := by linarith
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) h]
    · exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) h3.le

end TwoColours
