module

public import Chord.ChordLevelMeanAverage
public import Chord.LowerEOriginIdentify

@[expose] public section

/-! The mean slope is nonnegative for deficits in [0,1],
as needed on the lower boundary of the upper mean segment. -/

open Set MeasureTheory

namespace Chord.AnalyticKernel

theorem curveJ_nonneg_of_unit_deficit (m : ℝ) {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    0 ≤ curveJ m δ s := by
  by_cases hs : s = 0
  · subst s
    simp [curveJ,kernelRatio,g]
  have h (pos : Bool) (a : ℝ) (ha : 0 < a) :
      0 ≤ curveJ m δ (if pos then a else -a) := by
    obtain ⟨hP,hK,_,_,hJ,_⟩ := curve_origin_variables pos m δ a ha
    let dt : ℝ := lowerEOriginMean pos δ
    have hdt : dt ∈ Icc (0 : ℝ) 1 := by
      cases pos
      · exact hδ
      · exact ⟨sub_nonneg.mpr hδ.2,sub_le_self _ hδ.1⟩
    have hY : a*psi 1 a ≤ 1 := by
      rw [← one_sub_exp_neg_eq_mul_psi]
      exact sub_le_self _ (Real.exp_pos _).le
    have hW : 0 ≤ 1-dt*a*psi 1 a := by
      rw [mul_assoc]
      exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hY hdt.1).trans (by simpa only [mul_one] using hdt.2))
    rw [hJ]
    exact div_nonneg (mul_nonneg hK hW) (sq_nonneg _)
  rcases lt_or_gt_of_ne hs with hn | hp
  · simpa only [Bool.false_eq_true,ite_false,neg_neg] using h false (-s) (neg_pos.mpr hn)
  · exact h true s hp

theorem finiteChordLevel_meanSlope_nonneg {d : ℕ} (hd : 0 < d) {m V L : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (hV : 0 < V) (hL : 0 < L)
    (hδ : chordLevelDeficit d m (V/(d : ℝ)) L ∈ Icc (0 : ℝ) 1) :
    0 ≤ -levelDifferential d L m V (1,0) := by
  let δ := chordLevelDeficit d m (V/(d : ℝ)) L
  let p : CurveParameters := (m,δ,V)
  have hv : 0 < V/(d : ℝ) := div_pos hV (Nat.cast_pos.mpr hd)
  have hp : p ∈ curveParameterDomain d := ⟨hm,(chordLevelDeficit_spec hd hm hv hL).1,hV⟩
  have hA := curveSignedIntegral_identity_pos hd hp hL.le
  apply nonneg_of_mul_nonneg_left _ hA
  rw [curveSignedIntegral_meanIdentity hd hm hV hL]
  unfold curveSignedIntegral
  apply sub_nonneg.mpr
  have hp₀ : 0 ≤ ∫ a in Ioi 0, curveWeight d m δ V a*(curveJ m δ a*kernelMomentMean m a) := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro a ha
    exact mul_nonneg (curveWeight_pos d m δ a hV.le).le
      (mul_nonneg (curveJ_nonneg_of_unit_deficit m hδ a) (kernelMomentMean_pos (m := m) ha).le)
  apply le_trans _ hp₀
  apply mul_nonpos_of_nonneg_of_nonpos hL.le
  apply setIntegral_nonpos measurableSet_Ioi
  intro a ha
  have ha' := mem_Ioi.mp ha
  have hφ : kernelMomentMean m (-a) ≤ 0 := by
    have h := g₁_over_sg_pos m (neg_ne_zero.mpr ha'.ne')
    unfold kernelMomentMean
    rw [← div_mul_cancel₀ (g₁ m (-a)/g m (-a)) (neg_ne_zero.mpr ha'.ne'),div_div,
      mul_comm (g m (-a))]
    exact mul_nonpos_of_nonneg_of_nonpos h.le (neg_nonpos.mpr ha'.le)
  exact mul_nonpos_of_nonneg_of_nonpos (curveWeight_pos d m δ (-a) hV.le).le
    (mul_nonpos_of_nonneg_of_nonpos (curveJ_nonneg_of_unit_deficit m hδ (-a)) hφ)

end Chord.AnalyticKernel
