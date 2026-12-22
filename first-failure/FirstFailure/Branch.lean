module
public import FirstFailure.Taylor

@[expose] public section

/-! Direct parametrization of the two branches by their separation. -/
open Real Filter Set
open scoped Topology
noncomputable section
namespace FirstFailure

def lo (w : ℝ) := w/(exp w-1)
def hi (w : ℝ) := lo w+w
def H (y : ℝ) := y-1-log y
def u (w : ℝ) := H (lo w)
def J (w : ℝ) := Bnum w/(exp w-1)^2
def K (w : ℝ) := exp w*A w/(exp w-1)^2

variable {w : ℝ}
lemma denPos (hw : 0 < w) : 0 < exp w-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hw)
lemma Jpos (hw : 0 < w) : 0 < J w := div_pos (Bnum_pos hw) (pow_pos (denPos hw) _)
lemma Kpos (hw : 0 < w) : 0 < K w :=
  div_pos (mul_pos (exp_pos _) (A_pos hw)) (pow_pos (denPos hw) _)
lemma loPos (hw : 0 < w) : 0 < lo w := div_pos hw (denPos hw)
lemma loLt (hw : 0 < w) : lo w < 1 := by
  rw [lo, div_lt_iff₀ (denPos hw)]
  linarith [add_one_lt_exp hw.ne']
lemma hi_eq (hw : 0 < w) : hi w = exp w*lo w := by
  unfold hi lo
  have := denPos hw
  field_simp
  ring
lemma hiGt (hw : 0 < w) : 1 < hi w := by
  rw [hi_eq hw, lo, ← mul_div_assoc, lt_div_iff₀ (denPos hw)]
  have h := Bnum_pos hw
  unfold Bnum at h
  linarith
lemma shared (hw : 0 < w) : H (hi w) = u w := by
  have h : log (hi w) = w+log (lo w) := by
    rw [hi_eq hw, log_mul (exp_pos _).ne' (loPos hw).ne', log_exp]
  unfold u H
  rw [h, hi]
  ring

lemma loDeriv (hw : 0 < w) : HasDerivAt lo (-J w) w := by
  convert (hasDerivAt_id' w).div ((hasDerivAt_exp w).sub_const 1) (denPos hw).ne' using 1
  · rfl
  unfold J Bnum
  ring
lemma hiDeriv (hw : 0 < w) : HasDerivAt hi (K w) w := by
  convert (loDeriv hw).add (hasDerivAt_id' w) using 1
  · rfl
  unfold J K A Bnum
  have := denPos hw
  field_simp
  ring
lemma uDeriv (hw : 0 < w) : HasDerivAt u (J w/lo w-J w) w := by
  convert ((loDeriv hw).sub_const 1).sub ((loDeriv hw).log (loPos hw).ne') using 1
  · rfl
  ring
lemma uIncreasing : StrictMonoOn u (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun w hw => (uDeriv hw).continuousAt.continuousWithinAt)
  rw [isOpen_Ioi.interior_eq]
  intro w hw
  rw [(uDeriv hw).deriv, sub_pos, lt_div_iff₀ (loPos hw)]
  exact mul_lt_of_lt_one_right (Jpos hw) (loLt hw)

lemma loStart : Tendsto lo (𝓝[>] 0) (𝓝 1) := by
  have h := (hasDerivAt_exp 0).tendsto_slope_zero_right.inv₀ (exp_pos 0).ne'
  unfold lo
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using h
lemma hiStart : Tendsto hi (𝓝[>] 0) (𝓝 1) := by
  unfold hi
  simpa [Pi.add_def] using loStart.add (tendsto_id.mono_left nhdsWithin_le_nhds)
lemma loEnd : Tendsto lo atTop (𝓝 0) := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).div
    (tendsto_const_nhds (x := (1 : ℝ)) |>.sub tendsto_exp_neg_atTop_nhds_zero)
    (by norm_num)
  simp only [pow_one, zero_div] at h
  apply h.congr'
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
  rw [lo, Pi.div_apply, exp_neg]
  have := exp_pos x
  have := denPos hx
  field_simp
lemma hiEnd : Tendsto hi atTop atTop := tendsto_atTop_mono' atTop
  (by filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx; exact le_add_of_nonneg_left (loPos hx).le)
  tendsto_id

lemma loAnti : StrictAntiOn lo (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _) (fun w hw => (loDeriv hw).continuousAt.continuousWithinAt)
  rw [isOpen_Ioi.interior_eq]
  exact fun w hw => by rw [(loDeriv hw).deriv]; exact neg_neg_of_pos (Jpos hw)

lemma hiMono : StrictMonoOn hi (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun w hw => (hiDeriv hw).continuousAt.continuousWithinAt)
  rw [isOpen_Ioi.interior_eq]
  exact fun w hw => by rw [(hiDeriv hw).deriv]; exact Kpos hw

lemma loImage {c : ℝ} (hc : 0 < c) : (fun w => c*lo w) '' Ioi 0 = Ioo 0 c := by
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨mul_pos hc (loPos hw),mul_lt_of_lt_one_right hc (loLt hw)⟩
  intro hx
  have h := loStart.const_mul c
  rw [mul_one] at h
  have e := loEnd.const_mul c
  rw [mul_zero] at e
  obtain ⟨v,hv,q⟩ := (Eventually.and (eventually_mem_nhdsWithin) (h.eventually (Ioi_mem_nhds hx.2))).exists
  obtain ⟨w,hw,r⟩ := ((eventually_gt_atTop (0 : ℝ)).and (e.eventually (Iio_mem_nhds hx.1))).exists
  exact isPreconnected_Ioi.intermediate_value hw hv
    (fun y hy => ((loDeriv hy).const_mul c).continuousAt.continuousWithinAt) ⟨r.le,q.le⟩

lemma hiImage {c : ℝ} (hc : 0 < c) : (fun w => c*hi w) '' Ioi 0 = Ioi c := by
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact lt_mul_of_one_lt_right hc (hiGt hw)
  intro hx
  have h := hiStart.const_mul c
  rw [mul_one] at h
  obtain ⟨v,hv,q⟩ := (Eventually.and (eventually_mem_nhdsWithin) (h.eventually (Iio_mem_nhds hx))).exists
  obtain ⟨w,hw,r⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((hiEnd.const_mul_atTop hc).eventually (eventually_gt_atTop x))).exists
  exact isPreconnected_Ioi.intermediate_value hv hw
    (fun y hy => ((hiDeriv hy).const_mul c).continuousAt.continuousWithinAt) ⟨q.le,r.le⟩

end FirstFailure
