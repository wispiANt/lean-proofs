module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Joined.Recover.EndPoissonAtoms
public import Joined.Recover.SectionTypeLawBridge

@[expose] public section

open Filter Set Finset MeasureTheory ProbabilityTheory Diffuse
open scoped Topology ENNReal

namespace Window.Recover

noncomputable section

theorem section_cellRate_eq (a : Parameters) (B : ℕ) (hr : 0 < a.r)
    (hEnds : 2*B*a.r ≤ a.n) (c : EndCell B) :
    (sectionCellRate (sectionCanonicalCell a hr B) c : ℝ) =
      (endCut a.r B (c.2.val+1)-endCut a.r B c.2.val : ℕ)/(a.r : ℝ) := by
  have hB : 0 < B := by
    by_contra! h
    have he : B = 0 := by omega
    subst B
    exact Fin.elim0 c.2
  have hFit : B*a.r ≤ a.n := by
    have he : 2*B*a.r = 2*(B*a.r) := by ring
    omega
  have hc : (univ.filter fun u => sectionCanonicalCell a hr B u = c).card =
      (endCell a.r B c : Row a.n).card := by
    have hleft : (univ : Finset (Fin (2*B*a.r) ⊕ Fin (a.n-2*B*a.r))).toLeft = Finset.univ := by
      ext x
      simp
    have h := section_endCounts_split (n := a.n) hEnds hr (univ : Row a.n) c
    simp only [Finset.map_univ_equiv, hleft, sectionCounts, endCounts, Finset.univ_inter] at h
    convert h using 1
    congr 1
  unfold sectionCellRate
  change (((univ.filter fun u => sectionCanonicalCell a hr B u = c).card : ℕ) : ℝ) / _ = _
  rw [hc, endCell_card hB hFit, NNReal.coe_natCast]

private theorem section_tvDist_le {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {b : ℝ}
    (h : ∀ S, MeasurableSet S → |μ.real S - ν.real S| ≤ b) :
    tvDist μ ν ≤ 2*b := by
  obtain ⟨S,hS⟩ := exists_isHahnDecomposition μ ν
  rw [hS.tvDist_eq]
  linarith only [(abs_le.mp (h S hS.measurableSet)).1,
    (abs_le.mp (h Sᶜ hS.measurableSet.compl)).2]

private theorem section_atom_bound {T : Type*} [Fintype T] [MeasurableSpace T]
    [DiscreteMeasurableSpace T] (μ ν : Measure T) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A : Set T) : |μ.real A - ν.real A| ≤ ∑ t, |μ.real {t} - ν.real {t}| := by
  classical
  have h (m : Measure T) [IsFiniteMeasure m] : m.real A = ∑ t ∈ univ.filter (· ∈ A), m.real {t} := by
    rw [MeasureTheory.sum_measureReal_singleton]
    congr
    ext t
    simp
  rw [h μ,h ν, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun _ _ _ => abs_nonneg _))

theorem section_poisson_counts_tv (a : Parameters) (B : ℕ)
    (ha : a.Valid) (hEnds : 2*B*a.r ≤ a.n)
    (hr : 0 < a.r) (hd : a.d ≤ a.n) (hcap : 4*B ≤ 2*B*a.r) :
    tvDist ((sectionTypeLaw a hr hd B).toMeasure.map sectionTypeCounts)
      (sectionPoissonCounts (sectionCellRate (sectionCanonicalCell a hr B))) ≤
        2 * (∑ τ, |(endTypeLaw a B).real {τ}-(endPoissonLaw a.r B).real {τ}|) +
        2 * (endPoissonLaw a.r B).real {none} := by
  classical
  let rate := sectionCellRate (sectionCanonicalCell a hr B)
  let ρ := Measure.pi fun c : EndCell B => poissonMeasure (rate c)
  haveI : IsProbabilityMeasure ρ := by unfold ρ; infer_instance
  let f := fun x : EndCell B → ℕ => fun c => (x c : ℝ)
  let g := sectionTypeCounts ∘ section_widenType hcap
  let A := endTypeLaw a B
  let P := endPoissonLaw a.r B
  haveI : IsProbabilityMeasure A := isProbabilityMeasure_endTypeLaw a ha B
  haveI : IsProbabilityMeasure P := isProbabilityMeasure_endPoissonLaw _ _
  have hf : Measurable f := Measurable.of_discrete
  have hg : Measurable g := Measurable.of_discrete
  have hrate (c : EndCell B) : rate c =
      ⟨(endCut a.r B (c.2.val+1)-endCut a.r B c.2.val : ℕ)/(a.r : ℝ),
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩ :=
    NNReal.eq (section_cellRate_eq a B hr hEnds c)
  have hP : P = ρ.map encodeEndCounts := by
    unfold P endPoissonLaw ρ
    simp only [hrate]
  have hρ : sectionPoissonCounts rate = ρ.map f := by
    unfold sectionPoissonCounts ρ f
    exact (Measure.pi_map_pi (fun _ => Measurable.of_discrete.aemeasurable)).symm
  rw [← section_widen_law a B hEnds hr hd hcap, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  change tvDist (A.map g) (sectionPoissonCounts rate) ≤ _
  refine (tvDist_triangle (A.map g) (P.map g) (sectionPoissonCounts rate)).trans (add_le_add ?_ ?_)
  · apply section_tvDist_le
    intro S hS
    rw [map_measureReal_apply hg hS, map_measureReal_apply hg hS]
    exact section_atom_bound A P _
  · have hEq (x : EndCell B → ℕ) (hx : (∑ c, x c) ≤ 4*B) :
        g (encodeEndCounts x) = f x := by
      simp only [encodeEndCounts,dif_pos hx,g,Function.comp_apply,section_widenType,Option.map_some,
        sectionTypeCounts,Option.elim_some,Fin.val_castLE,f]
      rfl
    have hBad : P.real {none} = ρ.real {x | 4*B < ∑ c, x c} := by
      rw [hP, map_measureReal_apply Measurable.of_discrete (measurableSet_singleton _)]
      congr 1
      ext x
      by_cases hx : (∑ c, x c) ≤ 4*B
      · simp [encodeEndCounts,hx,not_lt.mpr hx]
      · simp [encodeEndCounts,hx,lt_of_not_ge hx]
    rw [hP, hρ, Measure.map_map hg Measurable.of_discrete, hBad]
    apply section_tvDist_le
    intro S hS
    rw [map_measureReal_apply (hg.comp Measurable.of_discrete) hS, map_measureReal_apply hf hS]
    apply abs_le.mpr
    constructor
    · have hsub : f ⁻¹' S ⊆ (g ∘ encodeEndCounts) ⁻¹' S ∪ {x | 4*B < ∑ c, x c} := by
        intro x hx
        by_cases h : (∑ c, x c) ≤ 4*B
        · exact Or.inl (by simpa only [Set.mem_preimage,Function.comp_apply,hEq x h] using hx)
        · exact Or.inr (lt_of_not_ge h)
      linarith only [(measureReal_mono (μ := ρ) hsub).trans (measureReal_union_le _ _)]
    · have hsub : (g ∘ encodeEndCounts) ⁻¹' S ⊆ f ⁻¹' S ∪ {x | 4*B < ∑ c, x c} := by
        intro x hx
        by_cases h : (∑ c, x c) ≤ 4*B
        · exact Or.inl (by simpa only [Set.mem_preimage,Function.comp_apply,hEq x h] using hx)
        · exact Or.inr (lt_of_not_ge h)
      linarith only [(measureReal_mono (μ := ρ) hsub).trans (measureReal_union_le _ _)]

end

end Window.Recover
