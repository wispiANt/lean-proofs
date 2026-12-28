module

public import Chord.ChordCurveIntegralDerivative
public import Chord.ChordCurveExistence

@[expose] public section

/-! The residual of the finite level equation and its derivative
in the deficit coordinate. -/

open Set MeasureTheory

namespace Chord.AnalyticKernel

noncomputable def chordCurveResidual (d : ℕ) (m δ V L : ℝ) : ℝ :=
  (∫ t in Ioi 0, curveWeight d m δ V t) -
    L*(∫ t in Ioi 0, curveWeight d m δ V (-t))

theorem chordCurveResidual_eq_zero_iff {d : ℕ} (m δ V L : ℝ)
    (hV : 0 < V/(d : ℝ)) (hm : 0 < m)
    (hδ : δ < 1+(d : ℝ)*m) :
    chordCurveResidual d m δ V L = 0 ↔ Chord.chordTiltRatio d m δ (V/(d : ℝ)) = L := by
  let v := V/(d : ℝ)
  have hp : Chord.halfJ d (1-m) (1-δ) v =
      v*(∫ t in Ioi 0, curveWeight d m δ V t) := by
    unfold Chord.halfJ
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    simp only [curveWeight,curveDenominator,Chord.halfKernel_eq_g_pos,v,
      ← mul_div_assoc,show 1-m+(1-δ)-1 = 1-m-δ by ring]
  have hn : Chord.halfJ d m δ v = v*(∫ t in Ioi 0, curveWeight d m δ V (-t)) := by
    unfold Chord.halfJ
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    simp only [curveWeight,curveDenominator,Chord.halfKernel_eq_g_neg,v,
      ← mul_div_assoc,show (1-m-δ)*(-t)=(m+δ-1)*t by ring]
  have hN : 0 < Chord.halfJ d m δ v := Chord.halfJ_pos hm.le hV (by push_cast; linarith only [hδ])
  unfold Chord.chordTiltRatio chordCurveResidual
  constructor
  · intro h
    apply (div_eq_iff (ne_of_gt (show 0 < Chord.halfJ d m δ v from hN))).mpr
    rw [hp,hn,sub_eq_zero.mp h]
    ring
  · intro h
    have he := (div_eq_iff (ne_of_gt (show 0 < Chord.halfJ d m δ v from hN))).mp h
    rw [hp,hn] at he
    apply sub_eq_zero.mpr
    apply mul_left_cancel₀ hV.ne'
    convert he using 1
    ring

theorem hasDerivAt_chordCurveResidual_deficit {d : ℕ} (hd : 0 < d) {m δ V L : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (hV : 0 < V) (hδ : δ ∈ Chord.curveDeficitInterval d m) :
    HasDerivAt (fun z => chordCurveResidual d m z V L)
      (-(∫ t in Ioi 0, t*curveWeight d m δ V t)-
        L*(∫ t in Ioi 0, t*curveWeight d m δ V (-t))) δ := by
  let θ := min (δ+(d : ℝ)*(1-m)) (1+(d : ℝ)*m-δ)/3
  have hp : 0 < δ+(d : ℝ)*(1-m) := by linarith only [hδ.1]
  have hn : 0 < 1+(d : ℝ)*m-δ := sub_pos.mpr hδ.2
  have hθ : 0 < θ := div_pos (lt_min hp hn) (by norm_num)
  have hv : 0 < V/(d : ℝ) := div_pos hV (Nat.cast_pos.mpr hd)
  have hθp : -(d : ℝ)*(1-m) < δ-2*θ := by
    have he := min_le_left (δ+(d : ℝ)*(1-m)) (1+(d : ℝ)*m-δ)
    dsimp [θ]
    linarith only [hp,he]
  have hθn : δ+2*θ < 1+(d : ℝ)*m := by
    have he := min_le_right (δ+(d : ℝ)*(1-m)) (1+(d : ℝ)*m-δ)
    dsimp [θ]
    linarith only [hn,he]
  have hIpos := integrableOn_curveWeight_pos_exponential_moment hm.2 hv hθp
  have hIneg := integrableOn_curveWeight_neg_exponential_moment hm.1 hv hθn
  have hP := hasDerivAt_integral_curveWeight_line (m := m) (δ := δ) (V := V) (θ := θ) (σ := 1)
    hd hV hθ (by norm_num) (by simpa only [one_mul] using hIpos) 0 1 0
  have hN := hasDerivAt_integral_curveWeight_line (m := m) (δ := δ) (V := V) (θ := θ) (σ := -1)
    hd hV hθ (by norm_num) (by simpa only [neg_one_mul] using hIneg) 0 1 0
  have heP (t : ℝ) : curveSlope d m δ V 0 1 0 t = -(t*curveWeight d m δ V t) := by
    unfold curveSlope
    ring
  have heN (t : ℝ) : curveSlope d m δ V 0 1 0 (-t) = t*curveWeight d m δ V (-t) := by
    unfold curveSlope
    ring
  have hP' : HasDerivAt (fun r : ℝ => ∫ t in Ioi 0, curveWeight d m (δ+r) V t)
      (-(∫ t in Ioi 0, t*curveWeight d m δ V t)) 0 := by
    simpa only [mul_zero,add_zero,mul_one,one_mul,heP,integral_neg] using hP
  have hN' : HasDerivAt (fun r : ℝ => ∫ t in Ioi 0, curveWeight d m (δ+r) V (-t))
      (∫ t in Ioi 0, t*curveWeight d m δ V (-t)) 0 := by
    simpa only [mul_zero,add_zero,mul_one,neg_one_mul,heN] using hN
  let D := (-(∫ t in Ioi 0, t*curveWeight d m δ V t)-
    L*(∫ t in Ioi 0, t*curveWeight d m δ V (-t)))
  let F (r : ℝ) := chordCurveResidual d m (δ+r) V L
  have h : HasDerivAt F D 0 := hP'.sub (hN'.const_mul L)
  let R (r : ℝ) := r-δ
  have hR : HasDerivAt R 1 δ := (hasDerivAt_id δ).sub_const δ
  have h' := h.comp_of_eq δ hR (show 0 = R δ from (sub_self δ).symm)
  have he : (F ∘ R) = (fun r : ℝ => chordCurveResidual d m r V L) := by
    funext r
    simp only [Function.comp_apply,F,R]
    congr 1
    ring
  rwa [he,mul_one] at h'

end Chord.AnalyticKernel
