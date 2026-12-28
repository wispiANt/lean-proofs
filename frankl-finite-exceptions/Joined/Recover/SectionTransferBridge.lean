module

public import Joined.Recover.SectionPoissonBridge
public import Joined.SectionTransfer

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Diffuse
open scoped Topology ENNReal RealInnerProductSpace

namespace Window.Recover

noncomputable section

private theorem section_carrier_split {s : Sequence} (σ : SectionSpec s) (i : ℕ)
    (hEnds : 2*σ.B i*(s.params i).r ≤ (s.params i).n)
    (hr : 0 < (s.params i).r) (hcap : 4*σ.B i ≤ 2*σ.B i*(s.params i).r)
    (τ : EndType (σ.B i)) (g : Vec (σ.middle i)) :
    g ∈ σ.carrier i τ ↔
      (section_widenType hcap τ,g) ∈ sectionTypedCarrier
        (sectionTypedGaussian (sectionCanonicalType (s.params i) hr (σ.B i)) sectionDiscardTypes
          (sectionSplitFamily (s.params i) (σ.B i) (s.family i))
          (fun t => (((s.params i).d-sectionTypeSize t:ℕ):ℝ)/(σ.middle i))
          (g4Sigma (s.params i)) (sectionEdgeError (σ.middle i) (s.params i).r (σ.S i) σ.C₀))
        (σ.translation i) ((s.params i).r*σ.S i) := by
  change (∃ x ∈ σ.carrier₀ i τ, ∃ b ∈ σ.edgeBall i, g = x-σ.translation i+b) ↔
    (∃ x ∈ _, ∃ b ∈ _, g = x-σ.translation i+b)
  exact exists_congr fun x => and_congr (section_carrier₀_split σ i hEnds hr hcap τ x)
    (by rw [section_edgeBall_eq]; rfl)

private theorem section_transfer_excess_eq {s : Sequence} (hs : s.Base) (σ : SectionSpec s)
    (i : ℕ) (hEnds : 2*σ.B i*(s.params i).r ≤ (s.params i).n)
    (hr : 0 < (s.params i).r) (hcap : 4*σ.B i ≤ 2*σ.B i*(s.params i).r)
    (marks : EndCell (σ.B i) → ℝ) (v : Vec (σ.middle i)) (P ε : ℝ) :
    let a := s.params i
    let cell := sectionCanonicalCell a hr (σ.B i)
    let π := sectionTypeLaw a hr ((Nat.le_add_left _ _).trans (hs.1 i).1.2.2) (σ.B i)
    let E₀ := sectionTypedGaussian (sectionCanonicalType a hr (σ.B i)) sectionDiscardTypes
      (sectionSplitFamily a (σ.B i) (s.family i))
      (fun τ => ((a.d-sectionTypeSize τ:ℕ):ℝ)/σ.middle i)
      (g4Sigma a) (sectionEdgeError (σ.middle i) a.r (σ.S i) σ.C₀)
    let E := sectionTypedCarrier E₀ (σ.translation i) (a.r*σ.S i)
    let z := sectionCountScore (sectionCellRate cell) (fun j => marks j/P) ∘ sectionTypeCounts
    (π.toMeasure.prod (stdGaussian (Vec (σ.middle i)))).real
      {x | x ∈ E ∧ ε < z x.1+inner ℝ (P⁻¹ • v) x.2} =
      σ.mass i (fun τ => σ.carrier i τ ∩ {g | ε < (σ.endScore i marks τ+inner ℝ v g)/P}) := by
  classical
  intro a cell π E₀ E z
  let A := {x : SectionCellType (σ.B i) a.r × Vec (σ.middle i) |
    x ∈ E ∧ ε < z x.1+inner ℝ (P⁻¹ • v) x.2}
  have hE : MeasurableSet E := by
    exact sectionTypedCarrier_measurable E₀
      (sectionTypedGaussian_isClosed _ _ _ _ _ _) (σ.translation i) (a.r*σ.S i)
  have hz : Measurable z := Measurable.of_discrete
  have hScore : Measurable (fun x : SectionCellType (σ.B i) a.r × Vec (σ.middle i) =>
      z x.1+inner ℝ (P⁻¹ • v) x.2) :=
    (hz.comp measurable_fst).add ((innerSL ℝ (P⁻¹ • v)).continuous.measurable.comp measurable_snd)
  have hA : MeasurableSet A := hE.inter (measurableSet_lt measurable_const hScore)
  rw [← section_widen_law a (σ.B i) hEnds hr _ hcap,
    show ((endTypeLaw (s.params i) (σ.B i)).map (section_widenType hcap)).prod
        (stdGaussian (Vec (σ.middle i))) = _ from by
      simpa only [Measure.map_id] using
        (Measure.map_prod_map (endTypeLaw (s.params i) (σ.B i)) (stdGaussian (Vec (σ.middle i)))
          (Measurable.of_discrete (f := section_widenType hcap)) measurable_id),
    map_measureReal_apply (Measurable.of_discrete.prodMap measurable_id) hA,
    section_mass_eq_product σ i (hs.1 i).1 _ (fun τ =>
      (section_carrier_closed s σ i τ).measurableSet.inter (measurableSet_lt measurable_const (by fun_prop)))]
  apply congrArg (Measure.real _)
  ext x
  obtain ⟨τ,g⟩ := x
  change ((section_widenType hcap τ,g) ∈ E ∧ _) ↔ (g ∈ σ.carrier i τ ∧ _)
  rw [← section_carrier_split σ i hEnds hr hcap]
  refine and_congr_right fun hCar => ?_
  cases τ with
  | none =>
    obtain ⟨x,hx,_,_,_⟩ := hCar
    exact (by simpa [SectionSpec.carrier₀] using hx : False).elim
  | some counts =>
    have hScore : z (section_widenType hcap (some counts)) = σ.endScore i marks (some counts)/P := by
      simp only [z,Function.comp_apply,sectionCountScore,section_widenType,Option.map_some,
        sectionTypeCounts,Option.elim_some,Fin.val_castLE,SectionSpec.endScore]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro c _
      have hrate := section_cellRate_eq a (σ.B i) hr hEnds c
      change (sectionCellRate cell c : ℝ) = _ at hrate
      rw [hrate]
      ring
    change ε < z (section_widenType hcap (some counts)) + inner ℝ (P⁻¹ • v) g ↔
      ε < (σ.endScore i marks (some counts)+inner ℝ v g)/P
    rw [hScore,real_inner_smul_left]
    have he : σ.endScore i marks (some counts)/P + P⁻¹ * inner ℝ v g =
        (σ.endScore i marks (some counts)+inner ℝ v g)/P := by ring
    rw [he]

theorem section_transfer_checked : SectionTransferAt sectionCoverageConstant := by
  classical
  intro s hs σ hC hScale hB hLower marks v hmarks P hP₀ hPInf ε hε hEx
  let a := s.params
  let hr (i : ℕ) : 0 < (a i).r :=
    lt_of_lt_of_le (by decide : (0:ℕ) < 3) (hs.1 i).1.1
  let hd (i : ℕ) : (a i).d ≤ (a i).n := (Nat.le_add_left _ _).trans (hs.1 i).1.2.2
  let cell (i : ℕ) := sectionCanonicalCell (a i) (hr i) (σ.B i)
  let π (i : ℕ) := sectionTypeLaw (a i) (hr i) (hd i) (σ.B i)
  let δ (i : ℕ) := if σ.B i = 0 then 0 else Real.exp (-(σ.B i:ℝ)/7)
  let P' (i : ℕ) := Real.sqrt (((∑ j, (marks i (cell i j))^2)/((a i).r:ℝ))+‖v i‖^2)
  have hGeom := section_geometry hs σ hScale
  have hEnds : ∀ᶠ i in atTop, 2*σ.B i*(a i).r ≤ (a i).n :=
    hGeom.mono fun i hi =>
      (Nat.mul_le_mul_right (a i).r (Nat.mul_le_mul_right (σ.B i) (by decide : 2 ≤ 4))).trans
        hi.2.2.2.2.2.1
  have hcap (i : ℕ) : 4*σ.B i ≤ 2*σ.B i*(a i).r := by
    have h := Nat.mul_le_mul_left (2*σ.B i) ((by decide : 2 ≤ 3).trans (hs.1 i).1.1)
    convert h using 1 <;> ring
  have hP : P' =ᶠ[atTop] P := by
    filter_upwards [hEnds] with i hi
    unfold P' P SectionSpec.testVariance
    congr 1
    have hsum := sectionCellRate_sum_sq (cell i) (marks i) 1
    simp only [div_one,one_pow,one_mul] at hsum
    rw [← hsum]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    rw [section_cellRate_eq (a i) (σ.B i) (hr i) hi c]
  have hPZero (h : σ.B = 0) (i : ℕ) : P' i = 1 := by
    have hBi : σ.B i = 0 := congrFun h i
    haveI : IsEmpty (EndCell (σ.B i)) := ⟨fun c => by
      have hc := c.2.isLt
      simpa [hBi] using hc⟩
    haveI : IsEmpty (Fin (2*σ.B i*(a i).r)) := ⟨fun j => by
      have hj := j.isLt
      simpa [hBi] using hj⟩
    simpa [P',P,SectionSpec.testVariance] using hP₀ (congrFun h) i
  have hδ := section_discard_limit σ.B (hB.imp (fun h => funext h) id)
  have hDummy : ∀ᶠ i in atTop, (endTypeLaw (a i) (σ.B i)).real {none} ≤ δ i := by
    filter_upwards [hGeom,hEnds] with i hi he
    have hpm : (a i).d ≤ 2*σ.B i*(a i).r+σ.middle i := by
      rw [SectionSpec.middle,Nat.add_sub_of_le he]
      exact hd i
    have hrate : ((a i).d:ℝ)/(2*σ.B i*(a i).r+σ.middle i:ℕ) ≤ (3/2)/((a i).r:ℝ) := by
      rw [SectionSpec.middle,Nat.add_sub_of_le he]
      exact hi.2.2.2.2.2.2.2.1
    have hb := section_uniform_discard_mass (σ.B i) (a i).r (σ.middle i)
      (a i).d (hr i) hpm hrate
    have hm : (endTypeLaw (a i) (σ.B i)).real {none} =
        (π i).toMeasure.real {none} := by
      rw [← section_widen_law (a i) (σ.B i) he (hr i) (hd i) (hcap i),
        map_measureReal_apply Measurable.of_discrete (measurableSet_singleton _)]
      congr 1
      ext t
      cases t <;> simp [section_widenType]
    rw [hm]
    unfold π sectionTypeLaw
    rw [sectionFiberPMF_toMeasure_map, map_measureReal_apply Measurable.of_discrete (measurableSet_singleton _)]
    have hPre : (fun x : SectionRowSpace (a i) (σ.B i) =>
        sectionCanonicalType (a i) (hr i) (σ.B i) x.toLeft) ⁻¹'
          ({none} : Set (SectionCellType (σ.B i) (a i).r)) =
        {x | 4*σ.B i < x.toLeft.card} := by
      ext x
      change sectionCanonicalType (a i) (hr i) (σ.B i) x.toLeft = none ↔ _
      unfold sectionCanonicalType sectionRowType
      by_cases hc : 4*σ.B i < x.toLeft.card <;> simp [hc]
    rw [hPre]
    exact hb
  have hTV (h : Tendsto σ.B atTop atTop) : Tendsto (fun i =>
      tvDist ((π i).toMeasure.map sectionTypeCounts) (sectionPoissonCounts (sectionCellRate (cell i))))
      atTop (𝓝 0) := by
    have hL := (hPInf h).2
    have hPoissonDummy : Tendsto (fun i => (endPoissonLaw (a i).r (σ.B i)).real {none}) atTop (𝓝 0) := by
      have hδL := hδ.add hL
      rw [add_zero] at hδL
      apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hδL
      filter_upwards [hDummy] with i hi
      have h := single_le_sum (fun u _ => abs_nonneg
        ((endTypeLaw (a i) (σ.B i)).real {u}-(endPoissonLaw (a i).r (σ.B i)).real {u}))
        (mem_univ (none : EndType (σ.B i)))
      linarith only [hi,h,neg_abs_le ((endTypeLaw (a i) (σ.B i)).real {none}-
        (endPoissonLaw (a i).r (σ.B i)).real {none})]
    have hbound := (hL.const_mul 2).add (hPoissonDummy.const_mul 2)
    simp only [mul_zero,add_zero] at hbound
    apply squeeze_zero' (Eventually.of_forall fun _ => tvDist_nonneg) ?_ hbound
    filter_upwards [hEnds] with i hi
    exact section_poisson_counts_tv (a i) (σ.B i) (hs.1 i).1 hi (hr i) (hd i) (hcap i)
  have hMass (i : ℕ) : sliceFamilyMass (a i) (s.family i) =
      Window.density (Window.slice (a i).n (a i).d) (fun X => X ∈ s.family i) := by
    simp only [sliceFamilyMass,sliceMeasure,measureReal_def,Measure.uniformOfFinset_apply,
      ENNReal.toReal_div,ENNReal.toReal_natCast,Window.density,SetLike.mem_coe]
  let lower (i : ℕ) := min (1/2) (sliceFamilyMass (a i) (s.family i))
  have hLo : Tendsto lower atTop (𝓝 (1/2)) := by
    apply tendsto_order.mpr
    refine ⟨fun x hx => ?_,fun y hy => Eventually.of_forall fun i => (min_le_left _ _).trans_lt hy⟩
    filter_upwards [hLower ((1/2-x)/2) (by linarith)] with i hi
    exact lt_min hx (by linarith)
  change s.Diffuse ∧ Tendsto (fun i => sliceFamilyMass (a i) (s.family i)) atTop (𝓝 (1/2))
  rw [show (fun i => sliceFamilyMass (a i) (s.family i)) =
    (fun i => Window.density (Window.slice (a i).n (a i).d) (fun X => X ∈ s.family i)) from funext hMass]
  apply section_transfer_for_coverage_constant s hs σ.B σ.S σ.L₀
    (hB.imp (fun h => funext h) id) hScale.1 (Eventually.of_forall hScale.2.1) hScale.2.2.1
    (by simpa only [SectionSpec.middle,Nat.cast_mul] using hScale.2.2.2.1)
    hScale.2.2.2.2 marks hmarks v ε lower hε hLo ?_ hTV hPZero ?_ ?_
  · exact Eventually.of_forall fun i => (min_le_right _ _).trans_eq (hMass i)
  · exact fun h => (hPInf h).1.congr' hP.symm
  · refine hEx.congr' ?_
    filter_upwards [hP,hEnds] with i hp hi
    rw [← hp]
    have he := section_transfer_excess_eq hs σ i hi (hr i) (hcap i) (marks i) (v i) (P' i) (ε i)
    simp only [hC, SectionSpec.translation, sectionLogShift, SectionSpec.f, edgeDist,
      correctionVec, g4Sigma, SectionSpec.noiseScale, SectionSpec.middle] at he
    exact he.symm

end

end Window.Recover
