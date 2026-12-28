module

public import Joined.BridgeDirections
public import Joined.BridgeRootError
public import Joined.BridgeSliceMass
public import Joined.G4BenchmarkLimits
public import Joined.TestTransfer

@[expose] public section

/-! The pure benchmark supplies the half-density lower bound in G4. -/

open Filter Set MeasureTheory ProbabilityTheory Finset
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section

namespace Diffuse

private theorem window_countPrefix_eq {n : ℕ} (j : ℕ) (X : Finset (Fin n)) :
    Window.prefixCount j X = countPrefix X j := by
  unfold Window.prefixCount Window.initialSegment countPrefix
  congr 1
  ext i
  simp

theorem G4_benchmark_mass (s : Window.Sequence) (hs : s.Base)
    (hZ : Tendsto (fun i => (s.params i).Z) atTop (𝓝 0)) :
    ∃ K : ℕ → ℕ, (∀ᶠ i in atTop, Window.width (s.params i) (K i) < (s.params i).n) ∧
      Tendsto (fun i => let a := s.params i
        ((Window.block a (K i)).card:ℝ)/(a.n.choose a.d)) atTop (𝓝 (1/2)) := by
  obtain ⟨C,hC,μ,hμ⟩ := G4_bridge_laws s hs
  obtain ⟨K,hWidth,hCut,hErr⟩ := G4_benchmark_limits s hs C hC.le hZ
  let m (i : ℕ) := Window.width (s.params i) (K i)
  let b (i : ℕ) := g4BenchmarkScale (s.params i) (m i)
  let x (i : ℕ) := Real.log (2+(s.params i).W)
  let cut (i : ℕ) := ((K i:ℝ)-(s.params i).p*m i)/b i
  let err (i : ℕ) := C*(x i + bridgeEdgeLog (s.params i).n (s.params i).r (m i))/b i
  let X (i : ℕ) (z : Finset (Fin (s.params i).n) × Vec (s.params i).n) :=
    ((countPrefix z.1 (m i):ℝ)-(s.params i).p*m i)/b i
  let G (i : ℕ) (z : Finset (Fin (s.params i).n) × Vec (s.params i).n) :=
    ⟪prefixVec (s.params i).n (m i),z.2⟫ / ‖prefixVec (s.params i).n (m i)‖
  have hμP : ∀ᶠ i in atTop, IsProbabilityMeasure (μ i) :=
    hμ.mono fun i hi => bridge_joint_probability (μ i) hi.2.1
  have hG : ∀ᶠ i in atTop, MeasurePreserving (G i) (μ i) (gaussianReal 0 1) := by
    filter_upwards [hμ,hWidth] with i hμi hwi
    have hGauss : MeasurePreserving Prod.snd (μ i) (stdGaussian (Vec (s.params i).n)) :=
      ⟨measurable_snd,hμi.2.1⟩
    let v := prefixVec (s.params i).n (m i)
    have hn : 0 < ‖v‖ := by
      have hs : 0 < g4Sigma (s.params i)*‖v‖ := hwi.2.2
      exact pos_of_mul_pos_right hs (Real.sqrt_nonneg _)
    have hv : ‖‖v‖⁻¹ • v‖ = 1 :=
      norm_smul_inv_norm (norm_ne_zero_iff.mp hn.ne')
    have hp := (bridgeDirection_gaussian (‖v‖⁻¹ • v) hv).comp hGauss
    convert hp using 1
    funext z
    unfold G
    rw [Function.comp_apply,real_inner_smul_left]
    change _ = ‖v‖⁻¹ * ⟪v,z.2⟫
    rw [div_eq_inv_mul]
  have hx : Tendsto x atTop atTop := Real.tendsto_log_atTop.comp
    (tendsto_atTop_mono (fun i => le_add_of_nonneg_left (by norm_num)) (Window.Sequence.width_tendsto hs))
  let bad (i : ℕ) := (μ i).real {z | err i < |X i z-G i z|}
  have hbad : Tendsto bad atTop (𝓝 0) := by
    have hbound := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hx)).const_mul C
    rw [mul_zero] at hbound
    refine tendsto_const_nhds.squeeze' hbound (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [hμ,hμP,hWidth,hx.eventually_ge_atTop 1,G4_sigma_bounds s hs] with i hi hP hw hxi hsigma
    have hp := hw.2.2
    let a := s.params i
    have hbadSub : {z | err i < |X i z-G i z|} ⊆
        {z | ∃ j ≤ a.n, C*(x i+bridgeEdgeLog a.n a.r j) < |bridgeError a.p z.1 z.2 j|} := by
      intro z hz
      refine ⟨m i,hw.2.1.le,?_⟩
      change err i < |X i z-G i z| at hz
      unfold err X G at hz
      have hbn : b i = g4Sigma a*‖prefixVec a.n (m i)‖ := rfl
      have hσn : 0 < g4Sigma a := hsigma.1
      have he : (((countPrefix z.1 (m i):ℝ)-a.p*(m i:ℝ))/b i -
          ⟪prefixVec a.n (m i),z.2⟫/‖prefixVec a.n (m i)‖) =
            bridgeError a.p z.1 z.2 (m i)/b i := by
        rw [bridgeError_eq_inner,hbn]
        change _ = (_-g4Sigma a*⟪prefixVec a.n (m i),z.2⟫)/(g4Sigma a*‖prefixVec a.n (m i)‖)
        have hnorm : ‖prefixVec a.n (m i)‖ ≠ 0 := by
          change 0 < b i at hp
          intro h
          rw [hbn,h,mul_zero] at hp
          exact (lt_irrefl _ hp)
        field_simp [hσn.ne',hnorm]
      change C*(x i+bridgeEdgeLog a.n a.r (m i))/b i < |((countPrefix z.1 (m i):ℝ)-a.p*(m i:ℝ))/b i -
        inner ℝ (prefixVec a.n (m i)) z.2 / ‖prefixVec a.n (m i)‖| at hz
      rwa [he,abs_div,abs_of_nonneg hp.le,div_lt_div_iff_of_pos_right hp] at hz
    letI : IsProbabilityMeasure (μ i) := hP
    have hb := (measure_mono hbadSub).trans (hi.2.2 (x i) hxi)
    have hb' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rw [ENNReal.toReal_ofReal (by positivity)] at hb'
    exact hb'
  have hhalf := gaussian_coupled_cut_eventually_tendsto μ hμP X G cut err hG hCut hErr hbad
  refine ⟨K,hWidth.mono (fun i hi => hi.2.1),hhalf.congr' ?_⟩
  filter_upwards [hμ,hμP,hWidth] with i hμi hP hwi
  let a := s.params i
  let A := {Y : Finset (Fin a.n) | countPrefix Y (m i) ≤ K i}
  have hset : {z | X i z ≤ cut i} = Prod.fst ⁻¹' A := by
    ext z
    change (((countPrefix z.1 (m i):ℝ)-a.p*(m i:ℝ))/b i ≤ ((K i:ℝ)-a.p*(m i:ℝ))/b i) ↔ _
    rw [div_le_div_iff_of_pos_right hwi.2.2,sub_le_sub_iff_right]
    exact_mod_cast (Iff.rfl : (countPrefix z.1 (m i) ≤ K i) ↔ (countPrefix z.1 (m i) ≤ K i))
  letI : IsProbabilityMeasure (μ i) := hP
  letI : IsProbabilityMeasure ((μ i).map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr hP
  have hMeas : MeasurableSet A := MeasurableSet.of_discrete
  have hm := uniform_slice_event_mass ((μ i).map Prod.fst) hμi.1 A
  rw [hset,measureReal_def,← Measure.map_apply measurable_fst hMeas,← measureReal_def,hm]
  have he : (slice a.n a.d).filter (· ∈ A) = Window.block a (K i) := by
    ext z
    simp [A,Window.block,Window.slice,slice,m,window_countPrefix_eq,a]
  rw [he]

end Diffuse
