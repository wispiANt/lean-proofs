module

public import ClockMass

@[expose] public section

open Set Real Filter Topology TwoColours MeasureTheory
noncomputable section
namespace AllColours.Large
variable {r : ℕ} {a b L p : ℝ}

lemma int_split {f g k : ℝ → ℝ} {E : ℝ}
    (hf : ContinuousOn f (Icc 0 p)) (hg : ContinuousOn g (Icc 0 p))
    (he : ∀ v ∈ Icc (0:ℝ) p, k v = if v < E then f v else g v) :
    IntegrableOn k (Icc 0 p) := by
  have hi : IntegrableOn ((Iio E).piecewise f g) (Icc 0 p) :=
    Integrable.piecewise measurableSet_Iio.nullMeasurableSet (Integrable.integrableOn hf.integrableOn_Icc) (Integrable.integrableOn hg.integrableOn_Icc)
  refine hi.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
  exact (he v hv).symm

lemma prim_cont (n j : ℕ) : Continuous (primitive n j) :=
  continuous_iff_continuousAt.mpr fun v => (primitive_slope n j v).continuousAt

namespace Parameters
variable (P : Parameters r a b L)

lemma eta_cont : ContinuousOn (eta P.clock) (Ico 0 1) :=
  ((P.clock.hc.mono Ico_subset_Icc_self).sub continuousOn_id).div
    (continuousOn_const.sub continuousOn_id) (fun _ hv => (sub_pos.mpr hv.2).ne')

include P
lemma Y_cont : ContinuousOn (Y r a b) (Ico 0 1) :=
  fun _ hv => (P.toSplit.Y_der r hv.2).continuousAt.continuousWithinAt

lemma coeff_cont : ContinuousOn (coeff r a b) (Ico 0 1) := by
  have hw : ContinuousOn (fun v : ℝ => (b/(1-v))^r) (Ico 0 1) :=
    (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun x (hv : x ∈ Ico (0:ℝ) 1) => (sub_pos.mpr hv.2).ne')).pow _
  have hd : ContinuousOn (den r a b) (Ico 0 1) :=
    fun _ hv => (P.toSplit.den_der r hv.2).continuousAt.continuousWithinAt
  exact (continuousOn_const.mul (hw.div hd
    (fun _ hv => (P.toSplit.den_pos r hv.2).ne'))).div_const _

lemma dens_int (hp : p < 1) (j : ℕ) :
    IntegrableOn ((rates P.clock a b L).density P.clock b j) (Icc 0 p) := by
  have hs : Icc (0:ℝ) p ⊆ Ico 0 1 := fun _ hv => ⟨hv.1,hv.2.trans_lt hp⟩
  have hq : ∀ x ∈ Icc (0:ℝ) p, 1-x ≠ 0 := fun _ hx => (sub_pos.mpr (hs hx).2).ne'
  have hy := P.Y_cont.mono hs
  have he := P.eta_cont.mono hs
  have hd : ContinuousOn (rates P.clock a b L).dY (Icc 0 p) :=
    ((P.coeff_cont.mono hs).mul hy).neg.div (continuousOn_const.sub continuousOn_id) hq
  have hi := (prim_cont (r-1) j).comp_continuousOn he
  let F := fun dη => ordinary (r-1) j (Y r a b) (eta P.clock) (rates P.clock a b L).dY dη
  have h1 : ContinuousOn (fun _ => (1:ℝ)) (Icc 0 p) := continuousOn_const
  have hf (e : ℝ → ℝ) (he' : ContinuousOn e (Icc 0 p)) : ContinuousOn (F e) (Icc 0 p) := by
    unfold F ordinary
    have hm := (hd.mul hi).add (hy.mul (((he.pow j).mul
      ((h1.sub he).pow (r-1-j-1))).mul he'))
    exact (show ContinuousOn (fun _ => (0:ℝ)) (Icc 0 p) from continuousOn_const).sup hm.neg
  refine int_split (E := edge r a b L)
    (hf _ ((h1.sub he).neg.div (continuousOn_const.sub continuousOn_id) hq))
    (hf (fun _ => 0) continuousOn_const) ?_
  intro v _
  unfold F Rates.density ordinary
  simp only [rates,Y]
  split <;> rfl

lemma extra_int (hp : p < 1) (j : ℕ) :
    IntegrableOn ((rates P.clock a b L).extra P.clock b j p) (Icc 0 p) := by
  have hc := P.clock.hc.mono (Icc_subset_Icc (le_refl (0:ℝ)) hp.le)
  refine int_split (E := edge r a b L) (f := fun _ => 0) continuousOn_const
    (g := fun v => (rates P.clock a b L).weight P.clock b j p * (1-P.clock.h v)^(r-1-j-1))
    (continuousOn_const.mul ((continuousOn_const.sub hc).pow _)) ?_
  intro v hv
  by_cases h : v < edge r a b L
  · simp [Rates.extra,refusal,rates,h]
  have he : P.clock.h p = p := max_eq_right ((le_of_not_gt h).trans hv.2)
  have hz : (rates P.clock a b L).R p = 0 := by simp [rates,price,he]
  rw [Rates.extra,refusal,hz,show (rates P.clock a b L).dh v = 1 from ite_eq_right h,ite_eq_right h]
  simp

end Parameters
end AllColours.Large
