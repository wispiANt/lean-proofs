module

public import Joined.Recover.BoundedWidthPhase
public import Joined.Recover.SectionCoupledHigh
public import Joined.Recover.StarPrefixLimit

@[expose] public section

open Set Filter Finset MeasureTheory ProbabilityTheory Diffuse
open scoped Topology ENNReal NNReal

namespace Window.Recover

theorem bounded_width_star_on (s : Sequence) (hs : s.Base) {lam₀ : ℝ} (hCase : CaseS s lam₀)
    {σ : SectionSpec s} (P : SectionPricing s σ) (hB : Tendsto σ.B atTop atTop)
    (hPois : σ.poissonClose) (hCorrection : Tendsto P.correction atTop (𝓝 0))
    (hFit : ∀ᶠ i in atTop, 2*(σ.B i*(s.params i).r) < (s.params i).n)
    (hTail : ∀ᶠ i in atTop, σ.mass i (fun τ => σ.carrier i τ ∩
      {g | P.threshold i < P.score i τ g}) ≤ 1/(σ.B i : ℝ))
    (hTranslation : Tendsto (fun i => ‖σ.translation i‖) atTop (𝓝 0))
    (hCoupling : ∃ ν : ∀ i, Measure (Row (s.params i).n × Vec (σ.middle i)),
      (∀ i, σ.coupled i (ν i)) ∧ Tendsto (fun i => σ.couplingError i (ν i)) atTop (𝓝 0))
    {f : ℕ → ℕ} (hf : StrictMono f) {M : ℝ} (hP : ∀ i, P.scale (f i) ≤ M)
    (κ₀ : FiniteMeasure ℝ) (hκ₀ : (κ₀ : Measure ℝ) = ENNReal.ofReal lam₀ • Measure.dirac 1)
    (hκT : Tendsto (P.jumps ∘ f) atTop (𝓝 κ₀)) :
    ∀ᶠ i in atTop, (s.subseq f).family i = block ((s.subseq f).params i) 0 := by
  classical
  let r (i : ℕ) := (s.params (f i)).r
  let B (i : ℕ) := σ.B (f i)
  let b (i : ℕ) := P.marks (f i)
  let v (i : ℕ) := P.v (f i)
  have hlam : 0 ≤ lam₀ := by linarith only [hCase.1]
  obtain ⟨hV,hC⟩ := grid_marks_limit (fun i => endCellRate (r i) (B i)) b
    (fun i => gaussianScoreVariance (v i)) (fun i => P.marks_unit (f i)) hlam
    (P.jumps ∘ f) (fun _ => rfl) κ₀ hκ₀ hκT
  have hV' : Tendsto (fun i => highCountVariance (r i) (b i) (v i)) atTop (𝓝 0) := hV
  have hC' : Tendsto (fun i => highCountCenter (r i) (b i)) atTop (𝓝 lam₀) := hC
  have hBT : Tendsto B atTop atTop := hB.comp hf.tendsto_atTop
  have hε : Tendsto (fun i => P.correction (f i)*P.scale (f i)) atTop (𝓝 0) := by
    have hh := hCorrection.comp hf.tendsto_atTop
    refine (tendsto_zero_iff_abs_tendsto_zero _).mpr (squeeze_zero (fun _ => abs_nonneg _) ?_
      (by simpa only [zero_mul] using ((tendsto_zero_iff_abs_tendsto_zero _).mp hh).mul_const M))
    intro i
    change |P.correction (f i)*P.scale (f i)| ≤ |P.correction (f i)| * M
    rw [abs_mul,abs_of_nonneg (show 0 ≤ P.scale (f i) from Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hP i) (abs_nonneg _)
  have hInv : Tendsto (fun i => 4/(B i : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (4 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hBT)
  have hT : Tendsto (P.threshold ∘ f) atTop (𝓝 (-lam₀)) := by
    have hh := (hCase.2.comp hf.tendsto_atTop).neg
    change Tendsto (fun i => -(s.params (f i)).lam+4/(B i : ℝ)+
      P.correction (f i)*P.scale (f i)) atTop (𝓝 (-lam₀))
    simpa only [add_zero,Function.comp_apply] using (hh.add hInv).add hε
  have hSmall := section_high_type_mass s P hf hB hPois hTail hT hC' hV'
  let E (i : ℕ) (τ : EndType (σ.B i)) :=
    if 0 < highTypeCount (P.marks i) τ then σ.carrier i τ else ∅
  have hE (i : ℕ) (τ : EndType (σ.B i)) : MeasurableSet (E i τ) := by
    unfold E
    split_ifs
    · exact (section_carrier_closed s σ i τ).measurableSet
    · exact MeasurableSet.empty
  have hShift := section_shift_small_mass s hs σ E hE hf hTranslation hSmall
  obtain ⟨ν,hν,hBad⟩ := hCoupling
  have hMass (i : ℕ) : IsProbabilityMeasure (ν i) := by
    letI := isProbabilityMeasure_sliceMeasure (s.params i) (hs.1 i).1
    haveI : IsProbabilityMeasure ((ν i).map Prod.fst) := (hν i).1.symm ▸ inferInstance
    exact Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable
  have hJ (i : ℕ) := high_mark_cut (P.pl (f i)) (P.pr (f i))
    (P.pl_nonneg (f i)) (P.pr_nonneg (f i))
  choose J hJ hMark using hJ
  let y (i : ℕ) := endCut (r i) (B i) (J i)
  have hRate (i : ℕ) : (y i : ℝ)/(r i : ℝ) = highCountCenter (r i) (b i) := by
    have hr : 0 < r i := (by decide : 0 < 3).trans_le (hs.1 (f i)).1.1
    exact (high_mark_cut_rate hr (hJ i) (b i) (hMark i)).symm
  have hY : Tendsto (fun i => (y i : ℝ)/(r i : ℝ)) atTop (𝓝 lam₀) :=
    hC'.congr fun i => (hRate i).symm
  have hy : ∀ᶠ i in atTop, y i ≤ (s.params (f i)).n := by
    filter_upwards [hBT.eventually (eventually_ge_atTop 1), hf.tendsto_atTop.eventually hFit] with i hB₀ hN
    have h := (endCut_monotone (r i) (B i) (hJ i)).trans_eq (endCut_last hB₀)
    change y i ≤ (s.params (f i)).n
    change endCut (r i) (B i) (J i) ≤ _
    exact h.trans (by dsimp [B,r]; omega)
  have hHit : Tendsto (fun i => (sliceMeasure (s.params (f i))).real {X |
      X ∈ s.family (f i) ∧ 0 < Window.prefixCount (y i) X}) atTop (𝓝 0) := by
    letI (i : ℕ) : IsProbabilityMeasure (ν i) := hMass i
    have hUpper (i : ℕ) := coupled_high_prefix_bound s P (f i) (hs.1 (f i)).1 (ν (f i))
      (hν (f i)) (hJ i) (hMark i)
    refine squeeze_zero (fun i => measureReal_nonneg) hUpper ?_
    simpa only [zero_add,Function.comp_apply,E] using (hBad.comp hf.tendsto_atTop).add hShift
  exact star_recovery_of_hit_mass (s.subseq f) (recovery_base_subseq s hs hf)
    (recovery_caseS_subseq s hCase hf) y hy hY hHit

end Window.Recover
