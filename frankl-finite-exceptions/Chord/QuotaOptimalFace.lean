module

public import Chord.QuotaRangeOptimization

@[expose] public section

/-! If every maximizing range vertex is a unit vector, the entire
optimal face consists of unit range vectors. Minimize each coordinate
over the optimal face to recover this without a vertex enumeration. -/

namespace Chord

theorem quota_optimal_unit_ranges {ι : Type*} [Fintype ι]
    (A : Finset (Finset ι)) (p : ι → ℝ) (c : ℝ)
    {w : ι → ℝ} {b : ℝ} (hwb : (w,b) ∈ quotaPolytope A)
    (hmax : ∀ x ∈ quotaPolytope A, quotaDeficitLinear p c x ≤ quotaDeficitLinear p c (w,b))
    (hvertex : ∀ x ∈ (quotaPolytope A).extremePoints ℝ,
      (∀ y ∈ quotaPolytope A, quotaDeficitLinear p c y ≤ quotaDeficitLinear p c x) →
        ∀ i, x.1 i = 1) :
    ∀ i, w i = 1 := by
  intro i
  let S := quotaPolytope A
  let f := quotaDeficitLinear p c
  let F := {q ∈ S | ∀ x ∈ S, f x ≤ f q}
  have he : IsExposed ℝ S F := fun _ => ⟨f,rfl⟩
  have hF : IsCompact F := he.isCompact (quotaPolytope_compact A)
  have hP : (w,b) ∈ F := ⟨hwb,hmax⟩
  let g : ((ι → ℝ) × ℝ) →L[ℝ] ℝ :=
    -((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ))
  let G := {q ∈ F | ∀ x ∈ F, g x ≤ g q}
  have hG : IsExposed ℝ F G := fun _ => ⟨g,rfl⟩
  obtain ⟨q,hq,hm⟩ := hF.exists_isMaxOn ⟨(w,b),hP⟩ g.continuous.continuousOn
  obtain ⟨v,hv⟩ := (hG.isCompact hF).extremePoints_nonempty ⟨q,hq,hm⟩
  have hv' : v ∈ S.extremePoints ℝ :=
    he.isExtreme.extremePoints_subset_extremePoints (hG.isExtreme.extremePoints_subset_extremePoints hv)
  have h := hv.1.2 (w,b) hP
  change -(w i) ≤ -(v.1 i) at h
  have hunit := hvertex v hv' hv.1.1.2 i
  rw [hunit] at h
  exact le_antisymm (hwb.1 i).2 (neg_le_neg_iff.mp h)

end Chord
