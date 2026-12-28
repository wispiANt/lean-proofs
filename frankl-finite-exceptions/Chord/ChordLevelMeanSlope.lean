module

public import Chord.ChordLevelDirection
public import Chord.ChordCurveAverage

@[expose] public section

/-! The first mean derivative formula in (8), with a strictly positive
correction to the derivative -1. -/

open MeasureTheory Set Filter

namespace Chord.AnalyticKernel

theorem curveSlope_mean_minus_deficit (d : ℕ) (m δ V s : ℝ) :
    curveSlope d m δ V 1 (-1) 0 s =
      (1+1/(d : ℝ))*V*g₁ m s/curveDenominator d m V s*curveWeight d m δ V s := by
  unfold curveSlope
  ring

theorem curveSlope_mean_minus_deficit_sign {d : ℕ} {m δ V s : ℝ} (hV : 0 < V) (hs : s ≠ 0) :
    0 < s*curveSlope d m δ V 1 (-1) 0 s := by
  rw [curveSlope_mean_minus_deficit]
  have hC : 0 < 1+1/(d : ℝ) := by positivity
  have hP : 0 < s*g₁ m s := by
    have h := (div_pos_iff.mp (g₁_over_sg_pos m hs))
    rcases h with h | h
    · exact mul_pos (pos_of_mul_pos_left h.2 (g_nonneg _ _)) h.1
    · exact mul_pos_of_neg_of_neg (neg_of_mul_neg_left h.2 (g_nonneg _ _)) h.1
  have h := mul_pos (div_pos (mul_pos (mul_pos hC hV) hP)
    (curveDenominator_pos d m s hV.le)) (curveWeight_pos d m δ s hV.le)
  convert h using 1 <;> ring

theorem reorderedResidualDifferential_mean_minus_deficit_pos {d : ℕ} (hd : 0 < d) {L : ℝ}
    (p : (ℝ × ℝ) × ℝ) (hp : curveReorder p ∈ curveParameterDomain d) (hL : 0 ≤ L) :
    0 < reorderedResidualDifferential d L p ((1,0),-1) := by
  let m := p.1.1
  let δ := p.2
  let V := p.1.2
  have hV : 0 < V := hp.2.2
  let v : CurveParameters := (1,-1,0)
  let f (s : ℝ) := curveSlope d m δ V 1 (-1) 0 s
  have hI (σ : ℝ) (hσ : |σ| = 1) : IntegrableOn (fun a => f (σ*a)) (Ioi 0) := by
    have hh := (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp
      (integrableOn_curveDifferential hd hp hσ)
    simp only [Function.comp_apply,ContinuousLinearMap.apply_apply,curveDifferential_apply,
      curveReorder_apply,v,f,m,δ,V] at hh ⊢
    exact hh
  have hP : IntegrableOn f (Ioi 0) := by simpa only [one_mul] using hI 1 (by norm_num)
  have hpos := integral_Ioi_pos_of_fn_pos hP (fun a ha =>
    pos_of_mul_pos_right (curveSlope_mean_minus_deficit_sign hV (mem_Ioi.mp ha).ne')
      (mem_Ioi.mp ha).le)
  have hneg : (∫ a in Ioi 0, f (-a)) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with a ha
    have h := curveSlope_mean_minus_deficit_sign (d := d) (m := m) (δ := δ) hV
      (neg_ne_zero.mpr (mem_Ioi.mp ha).ne')
    rw [neg_mul,neg_pos] at h
    exact (neg_of_mul_neg_right h (mem_Ioi.mp ha).le).le
  rw [reorderedResidualDifferential_apply hd L p ((1,0),-1) hp]
  change 0 < (∫ a in Ioi 0, f a)-L*(∫ a in Ioi 0, f (-a))
  exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hL hneg).trans_lt hpos)

theorem finiteChordLevel_meanDerivative_gt_neg_one {d : ℕ} (hd : 0 < d) {m V L : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (hV : 0 < V) (hL : 0 < L) :
    -1 < levelDifferential d L m V (1,0) := by
  let δ := chordLevelDeficit d m (V/(d : ℝ)) L
  let A := reorderedResidualDifferential d L ((m,V),δ)
  let k := levelDifferential d L m V (1,0)
  have hv : 0 < V/(d : ℝ) := div_pos hV (Nat.cast_pos.mpr hd)
  have hp : curveReorder ((m,V),δ) ∈ curveParameterDomain d :=
    ⟨hm,(chordLevelDeficit_spec hd hm hv hL).1,hV⟩
  have hA : A ((0,0),1) < 0 := reorderedResidual_deficit_partial_lt_zero hd _ hp hL.le
  have hB : 0 < A ((1,0),-1) := reorderedResidualDifferential_mean_minus_deficit_pos hd _ hp hL.le
  have hZero : A ((1,0),k) = 0 := levelDifferential_annihilates_residual hd hm hV hL (1,0)
  have he : (((1,0),k) : (ℝ × ℝ) × ℝ) = ((1,0),-1)+(k+1) • ((0,0),1) := by
    ext <;> simp [smul_eq_mul]
  rw [he,A.map_add,A.map_smul,smul_eq_mul] at hZero
  have h : 0 < k+1 := by
    by_contra! h
    have hn := mul_nonneg_of_nonpos_of_nonpos h hA.le
    linarith only [hn,hZero,hB]
  linarith only [h]

end Chord.AnalyticKernel
