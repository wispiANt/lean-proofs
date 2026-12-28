module

public import Joined.SectionCoupledAgreement
public import Joined.SectionMonotoneCarrier
public import Joined.SectionReturnToSlice
public import Joined.SectionScoreLimits
public import Joined.SectionSequenceCoupling

@[expose] public section

/-! The growing-ends transfer, with the cell-count law and the section
constructed from the original rows. -/

open Set Filter Finset Window MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal RealInnerProductSpace symmDiff
noncomputable section

namespace Diffuse

private theorem section_splitFamily_mem {a : Parameters} {B : ℕ} (h : 2*B*a.r ≤ a.n)
    (D : Family a.n) (X : SectionRowSpace a B) :
    X.map (sectionLayout h).toEmbedding ∈ D ↔ X ∈ sectionSplitFamily a B D := by
  rw [sectionSplitFamily,dite_eq_left h,Finset.mem_image]
  constructor
  · intro hx
    exact ⟨_,hx,by simp [Finset.map_map]⟩
  · rintro ⟨Y,hY,rfl⟩
    simpa [Finset.map_map] using hY

set_option maxHeartbeats 2500000 in
theorem section_transfer_for_coverage_constant (s : Window.Sequence) (hs : s.Base)
    (B S : ℕ → ℕ) (L₀ : ℕ → ℝ) (hB : B = 0 ∨ Tendsto B atTop atTop)
    (hS : Tendsto S atTop atTop) (hL₀ : ∀ᶠ i in atTop, ((s.params i).r:ℝ) ≤ L₀ i)
    (hL₀ratio : Tendsto (fun i => L₀ i/(s.params i).r) atTop atTop)
    (hMiddle : Tendsto (fun i => ((s.params i).r*S i:ℕ)/(((s.params i).n-2*B i*(s.params i).r:ℕ):ℝ))
      atTop (𝓝 0))
    (hGrowth : Tendsto (fun i => (B i:ℝ)^2/(s.params i).d+(B i:ℝ)*(s.params i).θ) atTop (𝓝 0))
    (ζ : ∀ i, SectionCells (B i) → ℝ) (hζ : ∀ i j, |ζ i j| ≤ 1)
    (v₀ : ∀ i, Vec ((s.params i).n-2*B i*(s.params i).r))
    (ε lower : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hLower : Tendsto lower atTop (𝓝 (1/2)))
    (hDensity : ∀ᶠ i in atTop, lower i ≤ Window.density (Window.slice (s.params i).n (s.params i).d)
      (fun X => X ∈ s.family i))
    (hTV : Tendsto B atTop atTop → Tendsto (fun i =>
      let a := s.params i
      let π := sectionTypeLaw a (lt_of_lt_of_le (by decide : (0:ℕ) < 3) (hs.1 i).1.1)
        ((Nat.le_add_left _ _).trans (hs.1 i).1.2.2) (B i)
      let cell := sectionCanonicalCell a (lt_of_lt_of_le (by decide : (0:ℕ) < 3) (hs.1 i).1.1) (B i)
      tvDist (π.toMeasure.map sectionTypeCounts) (sectionPoissonCounts (sectionCellRate cell)))
      atTop (𝓝 0)) :
    let C := sectionCoverageConstant
    let a := s.params
    let M (i : ℕ) := (a i).n-2*B i*(a i).r
    let cell (i : ℕ) := sectionCanonicalCell (a i) (lt_of_lt_of_le (by decide : (0:ℕ) < 3) (hs.1 i).1.1) (B i)
    let P (i : ℕ) := Real.sqrt (((∑ j, (ζ i (cell i j))^2)/((a i).r:ℝ))+‖v₀ i‖^2)
    (B = 0 → ∀ i, P i = 1) →
    (Tendsto B atTop atTop → Tendsto P atTop atTop) →
    (Tendsto (fun i =>
      let π := sectionTypeLaw (a i) (lt_of_lt_of_le (by decide : (0:ℕ) < 3) (hs.1 i).1.1)
        ((Nat.le_add_left _ _).trans (hs.1 i).1.2.2) (B i)
      let σ := g4Sigma (a i)
      let E₀ := sectionTypedGaussian (sectionRowType (cell i)) sectionDiscardTypes
        (sectionSplitFamily (a i) (B i) (s.family i))
        (fun τ => (((a i).d-sectionTypeSize τ:ℕ):ℝ)/M i) σ (sectionEdgeError (M i) (a i).r (S i) C)
      let E := sectionTypedCarrier E₀ (sectionLogShift (M i) σ C (L₀ i)) ((a i).r*S i)
      let z := sectionCountScore (sectionCellRate (cell i)) (fun j => ζ i j/P i) ∘ sectionTypeCounts
      (π.toMeasure.prod (stdGaussian (Vec (M i)))).real
        {p | p ∈ E ∧ ε i < z p.1+⟪(P i)⁻¹ • v₀ i,p.2⟫}) atTop (𝓝 0)) →
    Window.DiffuseClose s (fun i => Window.familyTest (s.family i)) ∧
    Tendsto (fun i => Window.density (Window.slice (a i).n (a i).d)
      (fun X => X ∈ s.family i)) atTop (𝓝 (1/2)) := by
  classical
  intro C a M cell P hP₀ hPInf hEx
  let r (i : ℕ) : ℝ := (a i).r
  let d (i : ℕ) := (a i).d
  let L (i : ℕ) := (a i).r*S i
  let σ (i : ℕ) := g4Sigma (a i)
  let ζ' (i : ℕ) (j : Fin (2*B i*(a i).r)) := ζ i (cell i j)
  let v (i : ℕ) := (P i)⁻¹ • v₀ i
  let τ (i : ℕ) := sectionRowType (cell i)
  let π (i : ℕ) := sectionTypeLaw (a i) (lt_of_lt_of_le (by decide : (0:ℕ) < 3) (hs.1 i).1.1)
    ((Nat.le_add_left _ _).trans (hs.1 i).1.2.2) (B i)
  let D (i : ℕ) := sectionSplitFamily (a i) (B i) (s.family i)
  let J (i : ℕ) := SectionJointSpace (a i) (B i)
  let E₀' (i : ℕ) := sectionTypedGaussian (τ i) sectionDiscardTypes (D i)
    (fun τ' => ((d i-sectionTypeSize τ':ℕ):ℝ)/M i) (σ i)
    (sectionEdgeError (M i) (a i).r (S i) C)
  let E₀ (i : ℕ) : Set (SectionCellType (B i) (a i).r × Vec (M i)) :=
    {p | p.2 ∈ E₀' i p.1}
  let h (i : ℕ) := sectionLogShift (M i) (σ i) C (L₀ i)
  let E (i : ℕ) := sectionTypedCarrier (E₀' i) (h i) (L i)
  let rate (i : ℕ) := sectionCellRate (cell i)
  let b (i : ℕ) (j : SectionCells (B i)) := ζ i j/P i
  let z (i : ℕ) : SectionCellType (B i) (a i).r → ℝ := sectionCountScore (rate i) (b i) ∘ sectionTypeCounts
  have hC : 0 < C := sectionCoverageConstant_pos
  have hGrow₀ : Tendsto (fun i => (B i:ℝ)^2/d i) atTop (𝓝 0) :=
    squeeze_zero (fun _ => by positivity) (fun i => le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (Sequence.theta_pos hs i).le)) hGrowth
  have hGrow₁ : Tendsto (fun i => (B i:ℝ)*(a i).θ) atTop (𝓝 0) :=
    squeeze_zero (fun i => mul_nonneg (Nat.cast_nonneg _) (Sequence.theta_pos hs i).le)
      (fun _ => le_add_of_nonneg_left (by positivity)) hGrowth
  have hGeom := section_eventual_geometry s hs B S L₀ hS hL₀ hGrow₀ hMiddle
  let Good (i : ℕ) := 2*B i*(a i).r ≤ (a i).n
  have hGood : ∀ᶠ i in atTop, Good i := by
    filter_upwards [hGeom] with i hi
    exact (Nat.mul_le_mul_right (a i).r (Nat.mul_le_mul_right (B i) (by decide : 2 ≤ 4))).trans hi.2.2.2.2.2.1
  have hpR : ∀ i, 0 < r i := fun i => by unfold r; exact_mod_cast (lt_of_lt_of_le (by decide : (0:ℕ) < 3) (hs.1 i).1.1 : 0 < (a i).r)
  have hp1 : ∀ᶠ i in atTop, 1 ≤ P i := by
    rcases hB with hb | hb
    · exact Eventually.of_forall fun i => (hP₀ hb i).ge
    · exact (hPInf hb).eventually_ge_atTop 1
  have hP2 (i : ℕ) : P i^2 = (∑ j, (ζ' i j)^2)/r i+‖v₀ i‖^2 :=
    Real.sq_sqrt (add_nonneg (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (hpR i).le) (sq_nonneg _))
  have hv (i : ℕ) : ‖v i‖ ≤ 1 := by
    by_cases hp : P i = 0
    · simp [v,hp]
    have hPnn : 0 ≤ P i := Real.sqrt_nonneg _
    have hp' := lt_of_le_of_ne hPnn (Ne.symm hp)
    have h : ‖v₀ i‖ ≤ P i := le_of_sq_le_sq (by
      rw [hP2]
      exact le_add_of_nonneg_left (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (hpR i).le)) hPnn
    rw [show ‖v i‖ = ‖(P i)⁻¹ • v₀ i‖ from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hPnn),
      ← div_eq_inv_mul,div_le_iff₀ hp',one_mul]
    exact h
  have hVar : ∀ᶠ i in atTop, (∑ j, (ζ' i j)^2)/(P i^2*r i)+‖v i‖^2 = 1 := by
    filter_upwards [hp1] with i hi
    have hp : 0 < P i := by linarith
    rw [show ‖v i‖ = ‖(P i)⁻¹ • v₀ i‖ from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
      mul_pow,inv_pow,← div_eq_inv_mul]
    field_simp
    have h := hP2 i
    field_simp at h
    linarith only [h]
  let η (i : ℕ) := if B i = 0 then 0 else (P i)⁻¹
  have hη : Tendsto η atTop (𝓝 0) := by
    rcases hB with hb | hb
    · simp [η,hb]
    · refine (tendsto_inv_atTop_zero.comp (hPInf hb)).congr' ?_
      filter_upwards [hb.eventually_gt_atTop 0] with i hi
      simp only [η,ite_eq_right hi.ne',Function.comp_apply]
  have hηB : ∀ᶠ i in atTop, 0 ≤ η i ∧ ∀ j, |b i j| ≤ η i := by
    filter_upwards [hp1] with i hi
    have hp : 0 < P i := by linarith
    by_cases hb : B i = 0
    · refine ⟨by simp [η,hb],fun j => ?_⟩
      have hj : j.2.val < 0 := by simpa only [hb,zero_pow (by decide : 2 ≠ 0)] using j.2.isLt
      omega
    · refine ⟨by simpa only [η,ite_eq_right hb] using inv_nonneg.mpr hp.le,fun j => ?_⟩
      rw [show b i j = ζ i j/P i from rfl,abs_div,abs_of_pos hp,show η i = (P i)⁻¹ from ite_eq_right hb]
      exact (div_le_div_of_nonneg_right (hζ i j) hp.le).trans_eq (one_div _)
  have hTVD : Tendsto (fun i => tvDist ((π i).toMeasure.map sectionTypeCounts)
      (sectionPoissonCounts (rate i))) atTop (𝓝 0) := by
    rcases hB with hb | hb
    · convert (tendsto_const_nhds (x := (0:ℝ))) using 1
      funext i
      have hBi : B i = 0 := congrFun hb i
      have hEmpty (j : SectionCells (B i)) : False := by
        have hj := j.2.isLt
        simp [hBi] at hj
      haveI : Subsingleton (SectionCells (B i) → ℝ) :=
        ⟨fun f g => funext fun j => (hEmpty j).elim⟩
      haveI : IsProbabilityMeasure ((π i).toMeasure.map sectionTypeCounts) :=
        (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
      have he : ((π i).toMeasure.map sectionTypeCounts) = sectionPoissonCounts (rate i) := by
        apply Measure.ext
        intro t _
        by_cases ht : t.Nonempty
        · obtain ⟨x,hx⟩ := ht
          have he : t = Set.univ := Set.eq_univ_iff_forall.mpr fun y => (Subsingleton.elim x y) ▸ hx
          simp [he]
        · simp [Set.not_nonempty_iff_eq_empty.mp ht]
      rw [he]
      simp [tvDist]
    · exact hTV hb
  have hCDF := section_vector_test_cdf_limit π (fun _ => sectionTypeCounts)
    (fun _ => Measurable.of_discrete) rate b v η hη
    (by filter_upwards [hVar,hηB] with i hi he
        rw [sectionCellRate_sum_sq]
        exact ⟨by rwa [add_comm],he⟩) hTVD
  obtain ⟨μ,hμ,hμQ,hμG⟩ := section_sequence_coupling s hs B S (by
    filter_upwards [hGeom] with i hi
    exact ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.1,hi.2.2.2.2.2.1,hi.2.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.2.1,hi.2.2.2.2.2.2.2.2.2.2.2⟩)
  letI : ∀ i, IsProbabilityMeasure (μ i) := hμ
  let G (i : ℕ) (x : J i) := (x.1,x.2.2)
  let Dr (i : ℕ) : Set (J i) := {x | x.2.1 ∈ D i}
  let At (i : ℕ) := (fun p : SectionCellType (B i) (a i).r × Vec (M i) => (p.1,p.2+h i)) ⁻¹' E₀ i
  let H (i : ℕ) := sectionTestSet (z i) (v i) 0
  have hClosed (i : ℕ) (t : SectionCellType (B i) (a i).r) : IsClosed (E₀' i t) :=
    sectionTypedGaussian_isClosed _ _ _ _ _ _ _
  have hE₀ (i : ℕ) : MeasurableSet (E₀ i) :=
    sectionTypedSet_measurable _ (fun t => (hClosed i t).measurableSet)
  have hE (i : ℕ) : MeasurableSet (E i) := sectionTypedCarrier_measurable _ (hClosed i) _ _
  have hDr (i : ℕ) : MeasurableSet (Dr i) := (MeasurableSet.of_discrete :
    MeasurableSet (↑(D i) : Set (SectionRowSpace (a i) (B i)))).preimage (measurable_fst.comp measurable_snd)
  have hGh (i : ℕ) : Measurable (G i) := by unfold G; fun_prop
  have hEqD : ∀ᶠ i in atTop, (μ i).real (Dr i) = Window.density
      (Window.slice (a i).n (a i).d) (fun X => X ∈ s.family i) := by
    filter_upwards [hGood,hμG] with i hg hm
    let e := sectionLayout hg
    let f (X : SectionRowSpace (a i) (B i)) := X.map e.toEmbedding
    have hfm : Measurable f := Measurable.of_discrete
    have hPre : f ⁻¹' ↑(s.family i) = (↑(D i) : Set (SectionRowSpace (a i) (B i))) := by
      ext X
      change f X ∈ s.family i ↔ X ∈ D i
      exact section_splitFamily_mem hg _ X
    have hL : Measure.map f (Measure.uniformOfFinset (sectionUniformSet (a i) (B i))) =
        Measure.uniformOfFinset (Window.slice (a i).n (a i).d) := section_uniform_map_equiv e (d i)
    have hRow := map_measureReal_apply (μ := μ i)
      (f := fun x : J i => x.2.1) (measurable_fst.comp measurable_snd)
      (MeasurableSet.of_discrete : MeasurableSet (↑(D i) : Set (SectionRowSpace (a i) (B i))))
    rw [hm.1,← hPre,← map_measureReal_apply hfm MeasurableSet.of_discrete,hL] at hRow
    rw [hPre] at hRow
    change (μ i).real ((fun x : J i => x.2.1) ⁻¹' ↑(D i)) = _
    rw [← hRow,measureReal_def,Measure.uniformOfFinset_apply,ENNReal.toReal_div]
    simp only [Window.density,ENNReal.toReal_natCast,SetLike.mem_coe]
  let δ (i : ℕ) := if B i = 0 then 0 else Real.exp (-(B i:ℝ)/7)
  let β (i : ℕ) := δ i+C*Real.exp (-Real.log (2+(S i:ℝ)))+4096*(B i:ℝ)^2/d i
  have hδ := section_discard_limit B hB
  have hβ : Tendsto β atTop (𝓝 0) := by
    have hS₀ : Tendsto (fun i => 2+(S i:ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (by norm_num))
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hS)
    have he : Tendsto (fun i => Real.exp (-Real.log (2+(S i:ℝ)))) atTop (𝓝 0) := by
      refine (tendsto_inv_atTop_zero.comp hS₀).congr (fun i => ?_)
      rw [Real.exp_neg,Real.exp_log (by positivity)]
      rfl
    have hz := (hδ.add (he.const_mul C)).add (hGrow₀.const_mul 4096)
    simp only [mul_zero,add_zero] at hz
    exact hz.congr (fun i => by dsimp [β]; ring)
  have hCover : Tendsto (fun i => (μ i).real (Dr i \ (G i ⁻¹' E₀ i))) atTop (𝓝 0) := by
    have hlim := hβ.add hδ
    rw [add_zero] at hlim
    exact tendsto_const_nhds.squeeze' hlim (Eventually.of_forall (fun _ => measureReal_nonneg))
      (hμG.mono fun _ hi => hi.2.2.2)
  have hHnorm : Tendsto (fun i => ‖h i‖) atTop (𝓝 0) := by
    have hInv : Tendsto (fun i => r i/L₀ i) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp hL₀ratio).congr (fun i => by simp [r,a,div_eq_mul_inv,mul_comm])
    have hlim := (hInv.const_mul (8*C^2)).sqrt
    rw [mul_zero,Real.sqrt_zero] at hlim
    refine tendsto_const_nhds.squeeze' hlim (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    filter_upwards [G4_sigma_bounds s hs,hGeom] with i hi hj
    have hp := correction_logarithmic (M i) (a i).r (σ i) C (L₀ i)
      (lt_of_lt_of_le (by decide : (0:ℕ) < 3) (hs.1 i).1.1) hi.2.1 hj.2.2.2.2.2.2.2.2.2.2.1
    exact Real.le_sqrt_of_sq_le hp.2.2
  have hAtE (i : ℕ) : At i ⊆ E i := by
    intro x hx
    simpa only [add_zero] using
      sectionTypedCarrier_add_ball (E₀' i) (h i) (L i) 0 (Submodule.zero_mem _) (by simp) x hx
  have hZD (i : ℕ) : Measurable (z i) := Measurable.of_discrete
  have hEx' : Tendsto (fun i =>
      ((π i).toMeasure.prod (stdGaussian (Vec (M i)))).real
        (E i \ sectionTestSet (z i) (v i) (ε i))) atTop (𝓝 0) := by
    refine hEx.congr (fun i => ?_)
    apply congrArg (Measure.real _)
    ext x
    change (x ∈ E i ∧ ε i < z i x.1+⟪v i,x.2⟫) ↔
      x ∈ E i ∧ ¬ (z i x.1+⟪v i,x.2⟫ ≤ ε i)
    rw [not_le]
  obtain ⟨hET,hAT,hDens,hAgree⟩ := section_coupled_agreement π μ G hGh hμQ Dr hDr E₀ E hE₀ hE
    z v h hv hHnorm ε lower hε hLower
    (by filter_upwards [hEqD,hDensity] with i he hd; rwa [he]) (Eventually.of_forall hAtE)
    hCDF hEx' hCover
  have hDens' : Tendsto (fun i => Window.density (Window.slice (a i).n (a i).d)
      (fun X => X ∈ s.family i)) atTop (𝓝 (1/2)) := hDens.congr' hEqD
  have hMove (i : ℕ) (j k : Fin (M i)) (hj : j < k) (p) (hp : p ∈ E i) (u : ℝ) (hu : 0 ≤ u) :
      (p.1,p.2+u • (EuclideanSpace.single k 1-EuclideanSpace.single j 1)) ∈ E i := by
    apply sectionTypedCarrier_add _ _ _ _ _ _ (Real.sqrt_nonneg _) _ _ _ ?_ p hp
    intro y _
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos hu (prefixVec_shift_nonpos hj)
  have hConst (i : ℕ) (p) (hp : p ∈ E i) (u : ℝ) :
      (p.1,p.2+u • (WithLp.toLp 2 fun _ => (1:ℝ))) ∈ E i := by
    apply sectionTypedCarrier_add _ _ _ _ _ _ (Real.sqrt_nonneg _) _ _ _ ?_ p hp
    intro y hy
    by_cases hm : M i = 0
    · have hz : prefixVec (M i) y = 0 := by
        ext k
        exact Fin.elim0 (Fin.cast hm k)
      rw [hz,inner_zero_left]
    · rw [real_inner_smul_right,prefixVec_inner_const (Nat.pos_of_ne_zero hm) hy]
      simp
  obtain ⟨u,hu,hUV,hProj⟩ := section_fit_monotone_normal π z v E At
    (fun i => endPrefixSpan (M i) (L i)) hE hv hMove hConst
    (fun i w hw hw₁ p hp => sectionTypedCarrier_add_ball (E₀' i) (h i) (L i) w hw hw₁ p hp)
    hCDF hET hAT
  let bad₀ (i : ℕ) : Set (J i) := {x | τ i x.2.1.toLeft ≠ x.1}
  let bad₁ (i : ℕ) : Set (J i) := {x | x.1 ∈ (sectionDiscardTypes : Finset (SectionCellType (B i) (a i).r))}
  let bad₂ (i : ℕ) : Set (J i) := {x | x.2.1.card ≠ d i}
  let bad₃ (i : ℕ) : Set (J i) := {x | ∃ y ≤ M i,
    sectionEdgeError (M i) (a i).r (S i) C y <
      |centeredPrefix x.2.1.toRight (((d i-sectionTypeSize x.1:ℕ):ℝ)/M i) y -
        σ i*⟪prefixVec (M i) y,x.2.2⟫|}
  let bad (i : ℕ) := bad₀ i ∪ (bad₁ i ∪ (bad₂ i ∪ bad₃ i))
  have hb₀ : Tendsto (fun i => (μ i).real (bad₀ i)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hμG.mono fun i hi => by
      change 0 = ((μ i) (bad₀ i)).toReal
      rw [show (μ i) (bad₀ i) = 0 from hi.2.1,ENNReal.toReal_zero])
  have hb₂ : Tendsto (fun i => (μ i).real (bad₂ i)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' (hμG.mono fun i hi => ?_)
    let B₂ : Set (SectionRowSpace (a i) (B i)) := {X | X.card ≠ d i}
    change 0 = (μ i).real (bad₂ i)
    rw [show bad₂ i = (fun x : J i => x.2.1) ⁻¹' B₂ from rfl,
      ← map_measureReal_apply (f := fun x : J i => x.2.1)
        (measurable_fst.comp measurable_snd) (MeasurableSet.of_discrete : MeasurableSet B₂),
      hi.1,measureReal_def,Measure.uniformOfFinset_apply]
    have hfilter (dec : DecidablePred (fun X => X ∈ B₂)) :
        @Finset.filter _ (fun X => X ∈ B₂) dec (sectionUniformSet (s.params i) (B i)) = ∅ := by
      apply Finset.filter_false_of_mem
      intro X hX hBad
      exact hBad ((mem_powersetCard.mp hX).2)
    rw [hfilter]
    simp
  have hb₁ : Tendsto (fun i => (μ i).real (bad₁ i)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' hδ (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [hGeom,hGood] with i hi hg
    have hm : 2*B i*(a i).r+M i = (a i).n := Nat.add_sub_of_le hg
    let I : Set (SectionCellType (B i) (a i).r) := (sectionDiscardTypes : Finset (SectionCellType (B i) (a i).r))
    let A : Set (SectionCellType (B i) (a i).r × Vec (M i)) := I ×ˢ Set.univ
    have hAm : MeasurableSet A := (MeasurableSet.of_discrete : MeasurableSet I).prod MeasurableSet.univ
    rw [show bad₁ i = G i ⁻¹' A by ext x; simp [bad₁,A,I,G],
      ← map_measureReal_apply (hGh i) hAm,hμQ i]
    change (((π i).toMeasure.prod (stdGaussian (Vec (M i)))) A).toReal ≤ δ i
    rw [show A = I ×ˢ Set.univ from rfl,Measure.prod_prod,measure_univ,mul_one]
    exact section_type_discard_mass (B i) (a i).r (M i) (d i) (lt_of_lt_of_le (by decide : (0:ℕ) < 3) (hs.1 i).1.1)
      (by rw [hm]; exact hi.2.2.2.1)
      (by rw [hm]; exact hi.2.2.2.2.2.2.2.1) (τ i) sectionDiscardTypes
      (sectionRowType_discard_iff _) (sectionUniformSet_nonempty _ ((Nat.le_add_left _ _).trans (hs.1 i).1.2.2) _)
  have hb₃ : Tendsto (fun i => (μ i).real (bad₃ i)) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze' hβ (Eventually.of_forall (fun _ => measureReal_nonneg))
      (hμG.mono fun i hi => hi.2.2.1)
  have hb : Tendsto (fun i => (μ i).real (bad i)) atTop (𝓝 0) := by
    have h := hb₀.add (hb₁.add (hb₂.add hb₃))
    simp only [add_zero] at h
    exact squeeze_zero (fun _ => measureReal_nonneg)
      (fun _ => (measureReal_union_le _ _).trans (add_le_add le_rfl
        ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))))) h
  have hG₀ (i : ℕ) : (μ i).map (fun x : J i => x.2.2) = stdGaussian (Vec (M i)) := by
    have h := congrArg (fun ν : Measure (SectionCellType (B i) (a i).r × Vec (M i)) =>
      ν.map Prod.snd) (hμQ i)
    rw [Measure.map_map measurable_snd (hGh i),measurePreserving_snd.map_eq] at h
    exact h
  have hMCDF (t : ℝ) : Tendsto (fun i => (μ i).real
      {x : J i | z i x.1+⟪v i,x.2.2⟫ ≤ t}) atTop (𝓝 (cdf (gaussianReal 0 1) t)) := by
    refine (hCDF t).congr fun i => ?_
    have hm := sectionTestSet_measurable (z i) (hZD i) (v i) t
    rw [← hμQ i,map_measureReal_apply (hGh i) hm]
    rfl
  have hBridge : ∀ᶠ i in atTop, ∀ x ∉ bad i,
      x.2.1.card = d i ∧ x.2.1.toRight.card = d i-sectionTypeSize x.1 ∧
      z i x.1 = (∑ k ∈ x.2.1.toLeft, ζ' i k)/P i-(∑ k, ζ' i k)/(r i*P i) ∧
      ∀ y ≤ M i, |centeredPrefix x.2.1.toRight (((d i-sectionTypeSize x.1:ℕ):ℝ)/M i) y-
        σ i*⟪prefixVec (M i) y,x.2.2⟫| ≤ C*(Real.log (2+(S i:ℝ))+1+
          Real.log (2+(min y (M i-y):ℕ)/r i)) := by
    refine Eventually.of_forall fun i x hx => ?_
    have h₀ : τ i x.2.1.toLeft = x.1 := by
      by_contra! hz
      exact hx (Or.inl hz)
    have h₁ : x.1 ∉ (sectionDiscardTypes : Finset (SectionCellType (B i) (a i).r)) := fun hz =>
      hx (Or.inr (Or.inl hz))
    have h₂ : x.2.1.card = d i := by
      by_contra! hz
      exact hx (Or.inr (Or.inr (Or.inl hz)))
    have hLeft := (sectionRowType_exact_size (cell i) x.1 h₁).2 x.2.1.toLeft h₀
    have hK : x.2.1.toRight.card = d i-sectionTypeSize x.1 := by
      have hh := card_toLeft_add_card_toRight (u := x.2.1)
      omega
    have hn : ¬4*B i < x.2.1.toLeft.card := by
      intro h
      exact h₁ (h₀ ▸ (sectionRowType_discard_iff (cell i) x.2.1.toLeft).mpr h)
    refine ⟨h₂,hK,?_,fun y hy => ?_⟩
    · rw [← h₀]
      exact sectionRowType_score (cell i) (ζ i) (P i) x.2.1.toLeft hn
    · exact le_of_not_gt (fun hh => hx (Or.inr (Or.inr (Or.inr ⟨y,hy,hh⟩))))
  obtain ⟨hClipErr,hCenterErr⟩ :=
    section_score_error_limits s hs B S hS P hp1 ζ' (fun i j => hζ i (cell i j)) hGrow₁ C hC.le
  obtain ⟨hW,hWcoord,hScores⟩ := section_centered_score_agreement μ ζ' z u v
    (fun i τ' => d i-sectionTypeSize τ') d P σ r (fun i => Real.log (2+(S i:ℝ))+1) C hC.le
    (hGeom.mono fun _ hi => ⟨hi.2.2.2.2.2.2.2.2.1,hi.2.2.2.2.2.2.2.2.2.1⟩)
    hu hv hUV hProj hMiddle
    (by filter_upwards [hp1,G4_sigma_bounds s hs] with i hi hj
        have hn : (0:ℝ) ≤ S i := Nat.cast_nonneg _
        have hh : 0 ≤ Real.log (2+(S i:ℝ)) := Real.log_nonneg (by linarith only [hn])
        exact ⟨by linarith,hj.1,hpR i,by linarith only [hh]⟩)
    hZD hG₀ hMCDF bad hb hBridge hClipErr
    (hCenterErr.congr' (hGood.mono fun i hi => by
      have he : ((2*B i*(a i).r:ℕ):ℝ)+(M i:ℝ) = (a i).n := by
        exact_mod_cast (Nat.add_sub_of_le hi)
      change |(∑ j, ζ' i j)/P i| * |1/r i-(a i).p| =
        |(∑ j, ζ' i j)/P i| * |1/r i-(d i:ℝ)/((Fintype.card (Fin (2*B i*(a i).r)):ℝ)+M i)|
      rw [Fintype.card_fin,he]
      rfl))
  let w (i : ℕ) := sectionClip (L i) (u i)
  let N (i : ℕ) := (2*B i*(a i).r:ℕ)+(M i:ℝ)
  let avg (i : ℕ) := (∑ j, ζ' i j)/(N i*P i)
  let c (i : ℕ) (j : Fin (2*B i*(a i).r) ⊕ Fin (M i)) :=
    sectionJoinedScore (ζ' i) (w i).ofLp (P i) (σ i) j-avg i
  let c₀ (i : ℕ) : Fin (a i).n → ℝ :=
    if hi : Good i then c i ∘ (sectionLayout hi).symm else 0
  have hN (i : ℕ) (hi : Good i) : N i = (a i).n := by
    unfold N
    exact_mod_cast (Nat.add_sub_of_le hi)
  have hRatio : Tendsto (fun i => (2*B i*(a i).r:ℕ)/N i) atTop (𝓝 0) := by
    have hBound := hGrow₀.const_mul 3
    rw [mul_zero] at hBound
    refine tendsto_const_nhds.squeeze' hBound (Eventually.of_forall (fun _ => by positivity)) ?_
    filter_upwards [hGeom,hGood] with i hi hg
    have hRate := hi.2.2.2.2.2.2.2.1
    change (a i).p ≤ (3/2)/r i at hRate
    have hd₀ : 0 < (d i:ℝ) := by exact_mod_cast hi.2.2.1
    have hN₀ : 0 < ((a i).n:ℝ) := by exact_mod_cast hi.2.1
    have h := (le_div_iff₀ (hpR i)).mp hRate
    rw [hN i hg]
    push_cast
    calc
      _ = 2*((B i:ℝ)/d i)*((a i).p*r i) := by unfold Parameters.p r d; field_simp [show (↑(a i).d:ℝ) ≠ 0 from hd₀.ne']
      _ ≤ 2*((B i:ℝ)/d i)*(3/2) := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ 3*((B i:ℝ)^2/d i) := by
        have hNat : B i ≤ B i*B i := by
          by_cases hz : B i = 0
          · simp [hz]
          · exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz)
        have hReal : (B i:ℝ) ≤ (B i:ℝ)^2 := by exact_mod_cast (by simpa [pow_two] using hNat)
        have hh := div_le_div_of_nonneg_right hReal hd₀.le
        linarith only [hh]
  have hPR : Tendsto (fun i => (a i).p*r i) atTop (𝓝 1) := by
    simpa only [r,mul_comm] using (Window.parameter_growth hs).1
  have hp : Tendsto (fun i => (a i).p) atTop (𝓝 0) := by
    have hR : Tendsto r atTop atTop := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hs.2.1
    have hu : Tendsto (fun i => 2/r i) atTop (𝓝 0) := by
      simpa only [one_div,div_eq_mul_inv,mul_zero,Function.comp_apply] using (tendsto_inv_atTop_zero.comp hR).const_mul (2:ℝ)
    exact tendsto_const_nhds.squeeze' hu
      (Eventually.of_forall (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      ((G4_sampling_rates s hs).mono fun _ hi => hi.2.2.2.2)
  have hNPos : ∀ᶠ i in atTop,
      0 < (a i).p ∧ (a i).p < 1 ∧ 0 < P i ∧ 0 < r i ∧ 0 < (Fintype.card (Fin (2*B i*(a i).r)):ℝ)+M i ∧
      0 < σ i ∧ (σ i)^2 = (a i).p*(1-(a i).p) := by
    filter_upwards [hGood,hGeom,hp1,G4_sigma_bounds s hs] with i hg hi hPi hσ
    have hp₀ := (one_div_pos.mpr (hpR i)).trans_le hi.2.2.2.2.2.2.1
    have hpu := (le_div_iff₀ (hpR i)).mp hi.2.2.2.2.2.2.2.1
    have hR8 : 8 ≤ r i := by unfold r; exact_mod_cast hi.1
    have hpp : (a i).p < 1 := by nlinarith only [hpu,hR8,mul_nonneg hp₀.le (sub_nonneg.mpr hR8)]
    refine ⟨hp₀,hpp,by linarith,hpR i,?_,hσ.1,Real.sq_sqrt (mul_nonneg hp₀.le (sub_nonneg.mpr hpp.le))⟩
    rw [Fintype.card_fin,show ((2*B i*(a i).r:ℕ):ℝ)+M i = _ from hN i hg]
    exact_mod_cast hi.2.1
  obtain ⟨hcSum,hcVar⟩ := section_joined_variance_limit ζ' v w r (fun i => (a i).p) P σ hNPos
    (by filter_upwards [hVar,hWcoord] with i hi hj; exact ⟨hi,hj.1⟩)
    (by simpa only [Fintype.card_fin] using hRatio) hp hPR hW
  have hc₀Sum : ∀ᶠ i in atTop, (∑ j, c₀ i j) = 0 := by
    filter_upwards [hGood,hcSum] with i hg hc
    rw [show c₀ i = c i ∘ (sectionLayout hg).symm from dite_eq_left hg]
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp (sectionLayout hg).symm (c i)]
    simpa only [c,avg,N,Fintype.card_fin] using hc
  have hcRaw : Tendsto (fun i => (a i).p*(∑ j, (c i j)^2)) atTop (𝓝 1) := by
    simpa only [c,avg,N,Fintype.card_fin] using hcVar
  have hc₀Var : Tendsto (fun i => (a i).p*(∑ j, (c₀ i j)^2)) atTop (𝓝 1) := by
    refine hcRaw.congr' (hGood.mono fun i hi => ?_)
    change (a i).p*(∑ j, (c i j)^2) = (a i).p*(∑ j, (c₀ i j)^2)
    rw [show c₀ i = c i ∘ (sectionLayout hi).symm from dite_eq_left hi]
    exact congrArg ((a i).p * ·) (Equiv.sum_comp (sectionLayout hi).symm (fun j => (c i j)^2)).symm
  have hEndMax : Tendsto (fun i => if B i = 0 then 0 else 1/P i) atTop (𝓝 0) := by
    simpa only [η,one_div] using hη
  have hSm : Tendsto (fun i => 8/Real.sqrt (S i:ℝ)) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hS))
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using h.const_mul (8:ℝ)
  let cap (i : ℕ) := (if B i = 0 then 0 else 1/P i)+8/Real.sqrt (S i:ℝ)
  have hCap : Tendsto cap atTop (𝓝 0) := by simpa only [cap,add_zero] using hEndMax.add hSm
  have hc₀Max : Tendsto (fun i => Window.maxAbs (c₀ i)) atTop (𝓝 0) := by
    have hlim := hCap.const_mul 2
    rw [mul_zero] at hlim
    refine tendsto_const_nhds.squeeze' hlim (Eventually.of_forall (fun _ => NNReal.coe_nonneg _)) ?_
    filter_upwards [hGood,hNPos,hWcoord,G4_sigma_bounds s hs,hS.eventually_gt_atTop 0] with i hg hp hc hσ hi
    have hDen : Real.sqrt (S i:ℝ) ≤ 2*(σ i*Real.sqrt (L i:ℝ)) := by
      apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (mul_nonneg hσ.1.le (Real.sqrt_nonneg _)))
      rw [Real.sq_sqrt (Nat.cast_nonneg _),mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
      have hm := mul_le_mul_of_nonneg_right hσ.2.1 (Nat.cast_nonneg (L i) : (0:ℝ) ≤ L i)
      have he : (1/(2*r i))*L i = (S i:ℝ)/2 := by unfold r L; push_cast; field_simp [show (↑(a i).r:ℝ) ≠ 0 from (hpR i).ne']
      rw [he] at hm
      nlinarith only [hm,(Nat.cast_nonneg (S i) : (0:ℝ) ≤ S i)]
    have hcap : 0 ≤ cap i := by
      unfold cap
      split <;> positivity
    have hRaw (j : Fin (2*B i*(a i).r) ⊕ Fin (M i)) :
        |sectionJoinedScore (ζ' i) (w i).ofLp (P i) (σ i) j| ≤ cap i := by
      cases j with
      | inl j =>
        have hb : B i ≠ 0 := by intro h; simpa [h] using j.isLt
        change |ζ' i j/P i| ≤ _
        simp only [abs_div,abs_of_pos hp.2.2.1,cap,ite_eq_right hb]
        exact (div_le_div_of_nonneg_right (hζ i (cell i j)) hp.2.2.1.le).trans
          (le_add_of_nonneg_right (by positivity))
      | inr j =>
        change |w i j/σ i| ≤ _
        rw [abs_div,abs_of_pos hσ.1]
        refine (div_le_div_of_nonneg_right (hc.2 j) hσ.1.le).trans ?_
        rw [div_div]
        have hS' : 0 < Real.sqrt (S i:ℝ)/2 := by positivity
        have hB := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) hS'
          (show Real.sqrt (S i:ℝ)/2 ≤ Real.sqrt (L i:ℝ)*σ i by rw [mul_comm]; linarith only [hDen])
        refine hB.trans ?_
        rw [show 4/(Real.sqrt (S i:ℝ)/2) = 8/Real.sqrt (S i:ℝ) by ring]
        exact le_add_of_nonneg_left (by split <;> positivity)
    have hAvg : |avg i| ≤ cap i := by
      have hEq := section_joined_score_sum (ζ' i) (w i).ofLp (P i) (σ i) hc.1
      have he : avg i = (∑ j, sectionJoinedScore (ζ' i) (w i).ofLp (P i) (σ i) j)/N i := by
        rw [hEq]
        unfold avg
        ring
      rw [he,abs_div,abs_of_pos (show 0 < N i by simpa only [N,Fintype.card_fin] using hp.2.2.2.2.1),
        div_le_iff₀ (show 0 < N i by simpa only [N,Fintype.card_fin] using hp.2.2.2.2.1)]
      exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hRaw j).trans_eq
        (by simp [N,Fintype.card_sum,nsmul_eq_mul,mul_comm]))
    apply g4_maxAbs_le_of_bound _ _ (by positivity)
    intro j
    change |c₀ i j| ≤ 2*cap i
    rw [show c₀ i = c i ∘ (sectionLayout hg).symm from dite_eq_left hg]
    change |sectionJoinedScore (ζ' i) (w i).ofLp (P i) (σ i) ((sectionLayout hg).symm j)-avg i| ≤ _
    exact (abs_sub _ _).trans (by have H := hRaw ((sectionLayout hg).symm j); linarith only [H,hAvg])
  have hLoss : Tendsto (fun i =>
      (Measure.uniformOfFinset (Window.slice (a i).n (a i).d)).real
        ((s.family i : Set _) ∆ {X | Window.score (c₀ i) X ≤ 0})) atTop (𝓝 0) := by
    have hlim := hAgree.add hScores
    rw [add_zero] at hlim
    refine tendsto_const_nhds.squeeze' hlim (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
    filter_upwards [hGood,hμG] with i hg hm
    let e := sectionLayout hg
    let f (x : J i) := x.2.1.map e.toEmbedding
    have hfm : Measurable f := (Measurable.of_discrete : Measurable
      (fun X : SectionRowSpace (a i) (B i) => X.map e.toEmbedding)).comp (measurable_fst.comp measurable_snd)
    have hMap : (μ i).map f = Measure.uniformOfFinset (Window.slice (a i).n (a i).d) := by
      have hh : Measure.map (fun X : SectionRowSpace (a i) (B i) => X.map e.toEmbedding)
          (Measure.uniformOfFinset (sectionUniformSet (a i) (B i))) = _ := section_uniform_map_equiv e (d i)
      have hfRow : Measurable (fun X : SectionRowSpace (a i) (B i) => X.map e.toEmbedding) :=
        Measurable.of_discrete
      have hRow : Measurable (fun x : J i => x.2.1) := measurable_fst.comp measurable_snd
      rw [← hm.1,Measure.map_map hfRow hRow] at hh
      exact hh
    have hDmap : f ⁻¹' ↑(s.family i) = Dr i := by
      ext x
      exact section_splitFamily_mem hg _ x.2.1
    have hTmap : f ⁻¹' {X | Window.score (c₀ i) X ≤ 0} = {x | (∑ j ∈ x.2.1, c i j) ≤ 0} := by
      ext x
      change Window.score (c₀ i) (f x) ≤ 0 ↔ _
      unfold Window.score f
      rw [show c₀ i = c i ∘ e.symm from dite_eq_left hg,Finset.sum_map]
      simp only [Function.comp_apply,Equiv.symm_apply_apply,Equiv.toEmbedding_apply]
      rfl
    rw [← hMap,map_measureReal_apply hfm MeasurableSet.of_discrete,preimage_symmDiff,hDmap,hTmap]
    exact (measureReal_symmDiff_le (μ := μ i) (t := G i ⁻¹' H i) _).trans_eq (by
      rw [symmDiff_comm (G i ⁻¹' H i)]
      change _ + (μ i).real ({x | (∑ j ∈ x.2.1, c i j) ≤ 0} ∆
        {x | z i x.1+⟪v i,x.2.2⟫ ≤ 0}) = _
      simp only [c,avg,N,w,Fintype.card_fin,H,L,M,a])
  have hShifted (i : ℕ) : Window.ShiftedTest (d := (a i).d) (Window.familyTest (s.family i)) := by
    have hf := (hs.1 i).2.2.2.2.1
    refine ⟨fun X _ => ?_,fun X _ x hx y hy hxy => ?_⟩
    · by_cases h : X ∈ s.family i <;> simp [Window.familyTest,h]
    · by_cases h : X ∈ s.family i
      · simp [Window.familyTest,h,hf X x y h hx hy hxy]
      · by_cases h' : Window.rightShift X x y ∈ s.family i <;> simp [Window.familyTest,h,h']
  exact ⟨section_original_diffuse_close s hShifted c₀ hc₀Sum hc₀Var hc₀Max hLoss,hDens'⟩

/-- The transfer holds with the same universal constant used for the
typed coverage estimate. -/
theorem section_transfer :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Window.Sequence) (hs : s.Base)
    (B S : ℕ → ℕ) (L₀ : ℕ → ℝ) (hB : B = 0 ∨ Tendsto B atTop atTop)
    (hS : Tendsto S atTop atTop) (hL₀ : ∀ᶠ i in atTop, ((s.params i).r:ℝ) ≤ L₀ i)
    (hL₀ratio : Tendsto (fun i => L₀ i/(s.params i).r) atTop atTop)
    (hMiddle : Tendsto (fun i => ((s.params i).r*S i:ℕ)/(((s.params i).n-2*B i*(s.params i).r:ℕ):ℝ))
      atTop (𝓝 0))
    (hGrowth : Tendsto (fun i => (B i:ℝ)^2/(s.params i).d+(B i:ℝ)*(s.params i).θ) atTop (𝓝 0))
    (ζ : ∀ i, SectionCells (B i) → ℝ) (hζ : ∀ i j, |ζ i j| ≤ 1)
    (v₀ : ∀ i, Vec ((s.params i).n-2*B i*(s.params i).r))
    (ε lower : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hLower : Tendsto lower atTop (𝓝 (1/2)))
    (hDensity : ∀ᶠ i in atTop, lower i ≤ Window.density (Window.slice (s.params i).n (s.params i).d)
      (fun X => X ∈ s.family i))
    (hTV : Tendsto B atTop atTop → Tendsto (fun i =>
      let a := s.params i
      let π := sectionTypeLaw a (lt_of_lt_of_le (by decide : (0:ℕ) < 3) (hs.1 i).1.1)
        ((Nat.le_add_left _ _).trans (hs.1 i).1.2.2) (B i)
      let cell := sectionCanonicalCell a (lt_of_lt_of_le (by decide : (0:ℕ) < 3) (hs.1 i).1.1) (B i)
      tvDist (π.toMeasure.map sectionTypeCounts) (sectionPoissonCounts (sectionCellRate cell)))
      atTop (𝓝 0)),
    let a := s.params
    let M (i : ℕ) := (a i).n-2*B i*(a i).r
    let cell (i : ℕ) := sectionCanonicalCell (a i) (lt_of_lt_of_le (by decide : (0:ℕ) < 3) (hs.1 i).1.1) (B i)
    let P (i : ℕ) := Real.sqrt (((∑ j, (ζ i (cell i j))^2)/((a i).r:ℝ))+‖v₀ i‖^2)
    (B = 0 → ∀ i, P i = 1) →
    (Tendsto B atTop atTop → Tendsto P atTop atTop) →
    (Tendsto (fun i =>
      let π := sectionTypeLaw (a i) (lt_of_lt_of_le (by decide : (0:ℕ) < 3) (hs.1 i).1.1)
        ((Nat.le_add_left _ _).trans (hs.1 i).1.2.2) (B i)
      let σ := g4Sigma (a i)
      let E₀ := sectionTypedGaussian (sectionRowType (cell i)) sectionDiscardTypes
        (sectionSplitFamily (a i) (B i) (s.family i))
        (fun τ => (((a i).d-sectionTypeSize τ:ℕ):ℝ)/M i) σ (sectionEdgeError (M i) (a i).r (S i) C)
      let E := sectionTypedCarrier E₀ (sectionLogShift (M i) σ C (L₀ i)) ((a i).r*S i)
      let z := sectionCountScore (sectionCellRate (cell i)) (fun j => ζ i j/P i) ∘ sectionTypeCounts
      (π.toMeasure.prod (stdGaussian (Vec (M i)))).real
        {p | p ∈ E ∧ ε i < z p.1+⟪(P i)⁻¹ • v₀ i,p.2⟫}) atTop (𝓝 0)) →
    Window.DiffuseClose s (fun i => Window.familyTest (s.family i)) ∧
    Tendsto (fun i => Window.density (Window.slice (a i).n (a i).d)
      (fun X => X ∈ s.family i)) atTop (𝓝 (1/2)) := by
  exact ⟨sectionCoverageConstant,sectionCoverageConstant_pos,section_transfer_for_coverage_constant⟩

end Diffuse
