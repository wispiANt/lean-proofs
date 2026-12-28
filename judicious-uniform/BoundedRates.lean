module

public import Clipped

@[expose] public section

open Set Real Filter Topology TwoColours MeasureTheory
noncomputable section
namespace AllColours.Bounded.Data
variable {r : ℕ} {a b d w p : ℝ} (P : Data r a b d w)

def de (v : ℝ) := ((slope a w v-1)*(1-v)+(ramp a w v-v))/(1-v)^2

def rates (R : ℝ → ℝ) : Rates where
  H := P.H
  R := R
  z := fun j p => if j ≤ 1 then 1-P.clock.h a else 1-P.clock.h p
  dh := slope a w
  dη := de (a := a) (w := w)
  dY := P.dY
  cut := a

lemma ec : ContinuousOn (eta P.clock) (Ico 0 1) :=
  ((P.clock.hc.mono Ico_subset_Icc_self).sub continuousOn_id).div
    (continuousOn_const.sub continuousOn_id) (fun _ hv => (sub_pos.mpr hv.2).ne')

lemma ed (hp : p < 1) :
    HasDerivAt (eta P.clock) (de (a := a) (w := w) p) p := by
  have hi := hasDerivAt_id' p
  refine (((ramp_der a w p).sub hi).div (hi.const_sub 1) (sub_pos.mpr hp).ne').congr_deriv ?_
  simp [de]; ring

lemma ea : AntitoneOn (eta P.clock) (Ico 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ico _ _) P.ec
  · exact fun x hx => (P.ed (interior_subset hx).2).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(P.ed (interior_subset hx).2).deriv,de]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [P.shape x]) (sq_nonneg _)

lemma H_cont : ContinuousOn P.H (Ioo 0 1) := by
  have hw := P.wc.mono Ioo_subset_Ico_self
  have hh : ContinuousOn (raw r a b d) (Ioo 0 1) := continuousOn_const.sub
    (continuousOn_const.mul (continuousOn_const.div hw (fun _ hv => (P.wpos hv).ne')))
  refine ((show ContinuousOn (fun _ => (0:ℝ)) (Ioo (0:ℝ) 1) from continuousOn_const).sup hh).congr ?_
  intro x hx
  rw [P.H_eq hx,P.y_eq hx]
  rfl

lemma Y_cont : ContinuousOn (potential r b P.H) (Ioo 0 1) :=
  (P.H_cont.div_const _).mul (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow _))

lemma boundary_anti (R : ℝ → ℝ) (j : ℕ) :
    AntitoneOn ((P.rates R).boundary P.clock b j) (Ico a 1) := by
  have sub : Ico a 1 ⊆ Ioo (0:ℝ) 1 := fun _ hv => ⟨P.ha.trans_le hv.1,hv.2⟩
  have he (v) (hv : v ∈ Ico a 1) : eta P.clock v ∈ Icc (0:ℝ) 1 := by
    have hm := (P.clock.hm (Ioo_subset_Icc_self (sub hv)) (by simp) hv.2.le).trans_eq P.clock.h1
    exact ⟨div_nonneg (sub_nonneg.mpr (P.clock.above _ (sub hv))) (sub_pos.mpr hv.2).le,
      (div_le_one (sub_pos.mpr hv.2)).mpr (by linarith)⟩
  intro x hx y hy hxy
  have hs := sub.trans Ioo_subset_Ico_self
  have h2 := P.toSplit.Y_anti r (hs hx) (hs hy) hxy
  have h3 := Large.primitive_mono (r-1) j (he y hy) (he x hx) (P.ea (hs hx) (hs hy) hxy)
  have h4 : 0 ≤ primitive (r-1) j (eta P.clock y) := by
    simpa [primitive] using Large.primitive_mono (r-1) j (by simp : (0:ℝ) ∈ Icc 0 1)
      (he y hy) (he y hy).1
  have h5 : 0 ≤ Large.Y r a b x := by
    rw [P.toSplit.Y_eq _ hx.2]
    exact (one_div_pos.mpr (P.toSplit.den_pos r hx.2)).le
  have eq (v : ℝ) (hv : v ∈ Ico a 1) :
      potential r b P.H v = Large.Y r a b v := by
    unfold Large.Y potential multiplier
    rw [P.hcanonical (sub hv) (P.da.le.trans hv.1)]
  unfold Rates.boundary
  simp only [rates,eq _ hx,eq _ hy]
  exact mul_le_mul h2 h3 h4 h5

include P in
lemma speed_cont : ContinuousOn (speed r a b d) (Ioo 0 1) := by
  have hw : ContinuousOn (fun v : ℝ => (b/(1-v))^r) (Ioo 0 1) :=
    (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun x (hv : x ∈ Ioo (0:ℝ) 1) => (sub_pos.mpr hv.2).ne')).pow _
  have hd : ContinuousOn (Large.den r a b) (Ioo 0 1) :=
    fun _ hv => (P.toSplit.den_der r hv.2).continuousAt.continuousWithinAt
  have hc : ContinuousOn (Large.coeff r a b) (Ioo 0 1) :=
    (continuousOn_const.mul (hw.div hd (fun _ hv => (P.toSplit.den_pos r hv.2).ne'))).div_const _
  apply ContinuousOn.piecewise (t := Iio d)
    (f := fun p => (r:ℝ)/p-lambda r a b d) (g := rate0 r a b)
  · intro x hx
    have he := hx.2
    rw [frontier_Iio,mem_singleton_iff] at he
    rw [he,lambda,sub_sub_cancel]
  · exact ((continuousOn_const.div continuousOn_id
      (fun v (hv : v ∈ Ioo (0:ℝ) 1) => hv.1.ne')).sub continuousOn_const).mono inter_subset_left
  · exact (hc.div (continuousOn_const.sub continuousOn_id)
      (fun _ hv => (sub_pos.mpr hv.2).ne')).mono inter_subset_left

end AllColours.Bounded.Data
