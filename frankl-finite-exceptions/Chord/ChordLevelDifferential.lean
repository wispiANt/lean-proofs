module

public import Chord.ChordCurveImplicit
public import Chord.ChordCurveMoments
public import Chord.ChordCurveAverage

@[expose] public section

/-! The finite level curve is strictly differentiable. The nonzero
partial derivative in the deficit coordinate comes from its strictly
positive half-line first moments. -/

open Set MeasureTheory

namespace Chord.AnalyticKernel

noncomputable def curveReorder : ((ℝ × ℝ) × ℝ) →L[ℝ] CurveParameters :=
  let first := ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ
  let m := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp first
  let V := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp first
  let δ := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  m.prod (δ.prod V)

theorem curveReorder_apply (p : (ℝ × ℝ) × ℝ) :
    curveReorder p = (p.1.1,p.2,p.1.2) := rfl

noncomputable def reorderedResidualDifferential (d : ℕ) (L : ℝ) (p : (ℝ × ℝ) × ℝ) :
    ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
  (halfIntegralDifferential d 1 (curveReorder p)-
    L • halfIntegralDifferential d (-1) (curveReorder p)).comp curveReorder

theorem hasStrictFDerivAt_reorderedResidual {d : ℕ} (hd : 0 < d) (L : ℝ)
    (p : (ℝ × ℝ) × ℝ) (hp : curveReorder p ∈ curveParameterDomain d) :
    HasStrictFDerivAt (fun x : (ℝ × ℝ) × ℝ => chordCurveResidual d x.1.1 x.2 x.1.2 L)
      (reorderedResidualDifferential d L p) p := by
  have hP := hasStrictFDerivAt_halfIntegral hd (curveReorder p) hp (σ := 1) (by norm_num)
  have hN := hasStrictFDerivAt_halfIntegral hd (curveReorder p) hp (σ := -1) (by norm_num)
  have h := (hP.sub (hN.const_smul L)).comp p curveReorder.hasStrictFDerivAt
  simpa only [reorderedResidualDifferential,Function.comp_apply,Pi.sub_apply,Pi.smul_apply,
    curveHalfIntegral,curveReorder_apply,chordCurveResidual,one_mul,neg_one_mul,smul_eq_mul] using h

theorem reorderedResidual_deficit_partial_lt_zero {d : ℕ} (hd : 0 < d) {L : ℝ}
    (p : (ℝ × ℝ) × ℝ) (hp : curveReorder p ∈ curveParameterDomain d) (hL : 0 ≤ L) :
    reorderedResidualDifferential d L p ((0,0),1) < 0 := by
  let m := p.1.1
  let V := p.1.2
  let δ := p.2
  change (m,δ,V) ∈ curveParameterDomain d at hp
  have ⟨hm,hδ,hV⟩ := hp
  let N := -(∫ t in Ioi 0, t*curveWeight d m δ V t)-
    L*(∫ t in Ioi 0, t*curveWeight d m δ V (-t))
  have hD : HasDerivAt (fun z => chordCurveResidual d m z V L) N δ :=
    hasDerivAt_chordCurveResidual_deficit hd hm hV hδ
  have hPlus : IntegrableOn (fun t => t*curveWeight d m δ V t) (Ioi 0) := by
    have h := integrableOn_curveWeight_power hd (p := (m,δ,V)) hp (σ := 1) (by norm_num) 1
    simpa only [one_mul,pow_one] using h
  have hMinus : IntegrableOn (fun t => t*curveWeight d m δ V (-t)) (Ioi 0) := by
    have h := integrableOn_curveWeight_power hd (p := (m,δ,V)) hp (σ := -1) (by norm_num) 1
    simpa only [neg_one_mul,pow_one] using h
  have hP := integral_Ioi_pos_of_fn_pos hPlus
    (fun t ht => mul_pos ht (curveWeight_pos d m δ t hV.le))
  have hN := integral_Ioi_pos_of_fn_pos hMinus
    (fun t ht => mul_pos ht (curveWeight_pos d m δ (-t) hV.le))
  have hN₀ : N < 0 := by
    unfold N
    exact (sub_le_self _ (mul_nonneg hL hN.le)).trans_lt (neg_lt_zero.mpr hP)
  have hF := (hasStrictFDerivAt_reorderedResidual hd L p hp).hasFDerivAt
  have hLine := hF.hasLineDerivAt ((0,0),1)
  have hPath₁ : HasDerivAt (fun z : ℝ => chordCurveResidual d m (δ+z) V L)
      (reorderedResidualDifferential d L p ((0,0),1)) 0 := by
    have he : (fun r : ℝ => chordCurveResidual d (p + r • ((0,0),1)).1.1
        (p + r • ((0,0),1)).2 (p + r • ((0,0),1)).1.2 L) =
        (fun z : ℝ => chordCurveResidual d m (δ+z) V L) := by
      funext z
      simp [m,δ,V,smul_eq_mul]
    unfold HasLineDerivAt at hLine
    rw [← he]
    exact hLine
  have hδpath : HasDerivAt (fun z : ℝ => δ+z) 1 0 := by
    simpa only [id_eq] using (hasDerivAt_id (0 : ℝ)).const_add δ
  have hD₀ : HasDerivAt (fun z => chordCurveResidual d m z V L) N (δ+0) := by
    rw [add_zero]
    exact hD
  have hPath₂ : HasDerivAt (fun z : ℝ => chordCurveResidual d m (δ+z) V L) N 0 := by
    have h := hD₀.comp 0 hδpath
    change HasDerivAt (fun z : ℝ => chordCurveResidual d m (δ+z) V L) (N*1) 0 at h
    simpa only [mul_one] using h
  simpa only [hPath₁.unique hPath₂] using hN₀

theorem hasStrictFDerivAt_finiteChordLevel {d : ℕ} (hd : 0 < d) {m V L : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (hV : 0 < V) (hL : 0 < L) :
    let p := ((m,V),chordLevelDeficit d m (V/(d : ℝ)) L)
    let A := reorderedResidualDifferential d L p
    HasStrictFDerivAt (fun x : ℝ × ℝ => chordLevelDeficit d x.1 (x.2/(d : ℝ)) L)
      (-(A ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).inverse ∘L
        (A ∘L ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)) (m,V) := by
  intro p A
  have hv : 0 < V/(d : ℝ) := div_pos hV (Nat.cast_pos.mpr hd)
  have hp : curveReorder p ∈ curveParameterDomain d :=
    ⟨hm,(chordLevelDeficit_spec hd hm hv hL).1,hV⟩
  exact hasStrictFDerivAt_chordLevelDeficit_of_residual hd hm hV hL
    (hasStrictFDerivAt_reorderedResidual hd L p hp)
    (ne_of_lt (reorderedResidual_deficit_partial_lt_zero hd p hp hL.le))

end Chord.AnalyticKernel
