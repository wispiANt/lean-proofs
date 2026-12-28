module

public import Chord.ChordNegativeMomentMeasure

@[expose] public section

/-! The negative-half probability measure gives positive mass to
every open interval inside the half-line. -/

open Set MeasureTheory

namespace Chord.AnalyticKernel

theorem negativeMomentMeasure_Ioo_pos {d : ℕ} (hd : 0 < d) {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < negativeMomentMeasure d p (Ioo a b) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let T (a : ℝ) := curveWeight d p.1 p.2.1 p.2.2 (-a)
  have hT : Integrable T μ := by
    change IntegrableOn T (Ioi 0)
    simpa only [mul_one] using (NegativeMomentGrowth.constant 1).integrableOn_weight hd hp
  have hAc : μ ≪ negativeMomentMeasure d p := by
    apply absolutelyContinuous_tilted
    simpa only [Real.exp_log (curveWeight_pos d p.1 p.2.1 _ hp.2.2.le)] using hT
  have hμ : 0 < μ (Ioo a b) := by
    change 0 < volume.restrict (Ioi (0 : ℝ)) (Ioo a b)
    rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr]
    · simpa only [Real.volume_Ioo,ENNReal.ofReal_pos,sub_pos] using hab
    · exact fun t ht => ha.trans_lt ht.1
  exact pos_iff_ne_zero.mpr (fun h => hμ.ne' (hAc h))

end Chord.AnalyticKernel
