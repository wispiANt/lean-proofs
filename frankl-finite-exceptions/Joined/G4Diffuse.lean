module

public import Joined.G4Normalize
public import Joined.G4ScoreTransfer

@[expose] public section

/-! The diverging diffuse-window statement in the shared window interface. -/

open Filter Set MeasureTheory ProbabilityTheory Finset
open scoped Topology RealInnerProductSpace symmDiff

noncomputable section

namespace Diffuse

private theorem g4_familyTest_shifted {a : Window.Parameters} {D : Window.Family a.n}
    (hD : Window.Shifted D) : Window.ShiftedTest (d := a.d) (Window.familyTest D) := by
  constructor
  · intro X _
    by_cases h : X ∈ D <;> simp [Window.familyTest,h]
  · intro X _ x hx y hy hxy
    by_cases h : X ∈ D
    · simp [Window.familyTest,h,hD X x y h hx hy hxy]
    · simp only [Window.familyTest,if_neg h]
      split <;> norm_num

private theorem g4_expectation_of_disagreement {M d : ℕ} (D : Window.Family M) (c : Fin M → ℝ)
    (μ : Measure (Finset (Fin M) × Vec M)) [IsProbabilityMeasure μ]
    (hμ : IsUniformSlice (k := d) (μ.map Prod.fst)) :
    Window.expectation (Window.slice M d) (fun X =>
      |Window.familyTest D X-(if 0 ≤ Window.score c X then 1 else 0)|) =
      μ.real ((Prod.fst ⁻¹' (D : Set (Finset (Fin M)))) ∆
        (Prod.fst ⁻¹' {X | 0 ≤ Window.score c X})) := by
  classical
  let E : Set (Finset (Fin M)) := (D : Set (Finset (Fin M))) ∆ {X | 0 ≤ Window.score c X}
  letI : IsProbabilityMeasure (μ.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hpre : ((Prod.fst ⁻¹' (D : Set (Finset (Fin M)))) ∆
        (Prod.fst ⁻¹' {X | 0 ≤ Window.score c X}) : Set (Finset (Fin M) × Vec M)) =
      Prod.fst ⁻¹' E := by ext X; rfl
  rw [hpre,measureReal_def,← Measure.map_apply measurable_fst MeasurableSet.of_discrete,← measureReal_def,
    uniform_slice_event_mass (μ.map Prod.fst) hμ E]
  have hcard : (Window.slice M d).card = M.choose d := by
    simp [Window.slice,Finset.card_powersetCard]
  unfold Window.expectation
  rw [hcard]
  congr 1
  rw [← sum_boole]
  exact sum_congr rfl fun X _ => by
    by_cases hx : X ∈ D <;> by_cases hs : 0 ≤ Window.score c X <;>
      simp [Window.familyTest,hx,hs,E,Set.mem_symmDiff]

theorem diffuse_diverging : Window.Stmt_G4 := by
  intro s hs hLam hZ
  obtain ⟨C,hC,μ,v,δ,hδ,hμ,hE⟩ := G4_carrier_approximation s hs hLam hZ
  have hv := hμ.mono fun _ h => h.2.2.2.2.2.1
  obtain ⟨hSec,hProj⟩ := G4_gaussian_transfer s hs C hLam v δ hδ hv
    (hμ.mono fun _ h => h.2.2.2.2.1) hE
  let w (i : ℕ) := g4ClipScore (s.params i) (-v i)
  have hAnti : ∀ᶠ i in atTop, ‖-v i‖ = 1 ∧ Antitone (-v i).ofLp ∧ ∑ j, (-v i) j = 0 := by
    filter_upwards [hμ] with i hi
    obtain ⟨h₁,h₂,h₃⟩ := hi.2.2.2.2.2
    refine ⟨by simp [h₁],fun a b hab => neg_le_neg (h₂ hab),?_⟩
    change (∑ j, -(v i) j) = 0
    rw [sum_neg_distrib,h₃,neg_zero]
  have hP : Tendsto (fun i => let a := s.params i
      ‖(endPrefixSpan a.n (g4ClipLength a)).starProjection (-v i)‖) atTop (𝓝 0) := by
    simpa only [map_neg,norm_neg,g4ClipLength] using hProj
  obtain ⟨hw₀,hw₁,hw₂⟩ := G4_clip_score_properties s hs hLam (fun i => -v i) hAnti hP
  have hJ := G4_gaussian_agreement s hs C hC.le hLam μ v δ hδ
    (hμ.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.2.1⟩) hSec
  have hT := G4_score_transfer s hs C hC.le hLam μ (fun i => -v i)
    (hμ.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1⟩)
    (hAnti.mono fun _ h => ⟨h.1,h.2.1⟩) hw₀
  let c (i : ℕ) := g4NormalizedScore (s.params i) (w i)
  have hPos : ∀ᶠ i in atTop, 0 < (s.params i).p ∧ 0 < ‖w i‖ := by
    filter_upwards [G4_sampling_rates s hs,hw₁.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))] with i hi hw
    have hr : 0 < ((s.params i).r:ℝ) := by
      exact_mod_cast (show 0 < (s.params i).r by have := hi.1; omega)
    exact ⟨(one_div_pos.mpr hr).trans_le hi.2.2.2.1,hw⟩
  refine ⟨fun i => g4_familyTest_shifted ((hs.1 i).2.2.2.2.1),c,?_,?_,?_⟩
  · filter_upwards [hPos,hw₂] with i hi hwi
    exact g4_normalize_score_properties (s.params i) (w i) hi.1 hi.2 hwi.1 hwi.2.1
  · exact g4_normalize_max_limit s hs hLam w hw₁ (hw₂.mono fun _ hi => hi.2.2)
  · have ht₀ := hJ.add hT
    rw [add_zero] at ht₀
    refine tendsto_const_nhds.squeeze' ht₀ (Eventually.of_forall fun _ =>
      div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)) ?_
    filter_upwards [hPos,hμ] with i hi hμi
    let a := s.params i
    let R : Set (Finset (Fin a.n) × Vec a.n) := Prod.fst ⁻¹' (s.family i : Set (Finset (Fin a.n)))
    let H : Set (Finset (Fin a.n) × Vec a.n) := Prod.snd ⁻¹' g4Halfspace (v i) 0
    let Q : Set (Finset (Fin a.n) × Vec a.n) := Prod.fst ⁻¹' {X | 0 ≤ -Window.score (w i).ofLp X}
    letI : IsProbabilityMeasure (μ i) := bridge_joint_probability _ hμi.2.1
    have hq : {X | 0 ≤ Window.score (c i) X} = {X | 0 ≤ -Window.score (w i).ofLp X} := by
      ext X
      exact g4_normalize_score_sign a (w i) hi.1 hi.2 X
    rw [g4_expectation_of_disagreement (s.family i) (c i) (μ i) hμi.1,hq]
    simp only [neg_neg]
    change (μ i).real (R ∆ Q) ≤ (μ i).real (R ∆ H)+(μ i).real (Q ∆ H)
    rw [symmDiff_comm Q H]
    exact measureReal_symmDiff_le _

end Diffuse
