module

public import Chord.ChordLevelDifferential
public import Chord.ChordIntegratedDifferential

@[expose] public section

/-! The tangent to a finite level curve annihilates the differential
of the signed residual. -/

open Set Filter MeasureTheory
open scoped Topology

namespace Chord.AnalyticKernel

noncomputable def levelDifferential (d : ℕ) (L m V : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  let δ := chordLevelDeficit d m (V/(d : ℝ)) L
  let A := reorderedResidualDifferential d L ((m,V),δ)
  (-(A ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).inverse) ∘L
    (A ∘L ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)

theorem levelDifferential_annihilates_residual {d : ℕ} (hd : 0 < d) {m V L : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (hV : 0 < V) (hL : 0 < L) (u : ℝ × ℝ) :
    let δ := chordLevelDeficit d m (V/(d : ℝ)) L
    reorderedResidualDifferential d L ((m,V),δ) (u,levelDifferential d L m V u) = 0 := by
  intro δ
  let D := levelDifferential d L m V
  let A := reorderedResidualDifferential d L ((m,V),δ)
  let A₀ := A ∘L ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ
  let A₁ := A ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ
  have hv : 0 < V/(d : ℝ) := div_pos hV (Nat.cast_pos.mpr hd)
  have hp : curveReorder ((m,V),δ) ∈ curveParameterDomain d :=
    ⟨hm,(chordLevelDeficit_spec hd hm hv hL).1,hV⟩
  have hA₁ : A₁ 1 ≠ 0 :=
    ne_of_lt (reorderedResidual_deficit_partial_lt_zero hd ((m,V),δ) hp hL.le)
  have hInv := isInvertible_real_linear_of_apply_one_ne_zero hA₁
  have hCancel := hInv.self_apply_inverse (A₀ u)
  change A (u,D u) = 0
  have hSplit : (u,D u) = (u,0)+(0,D u) := by simp
  rw [hSplit,A.map_add]
  change A₀ u + A₁ (-(A₁.inverse (A₀ u))) = 0
  rw [map_neg,hCancel,add_neg_cancel]

theorem reorderedResidualDifferential_apply {d : ℕ} (hd : 0 < d) (L : ℝ)
    (p u : (ℝ × ℝ) × ℝ) (hp : curveReorder p ∈ curveParameterDomain d) :
    reorderedResidualDifferential d L p u =
      (∫ a in Ioi 0, curveSlope d p.1.1 p.2 p.1.2 u.1.1 u.2 u.1.2 a) -
      L*(∫ a in Ioi 0, curveSlope d p.1.1 p.2 p.1.2 u.1.1 u.2 u.1.2 (-a)) := by
  unfold reorderedResidualDifferential
  rw [ContinuousLinearMap.comp_apply,sub_apply,smul_apply,
    halfIntegralDifferential_apply hd hp (by norm_num),
    halfIntegralDifferential_apply hd hp (by norm_num)]
  simp only [curveReorder_apply,smul_eq_mul,one_mul,neg_one_mul]

end Chord.AnalyticKernel
