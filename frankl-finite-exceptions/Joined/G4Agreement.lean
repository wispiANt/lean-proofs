module

public import Joined.G4GaussianTransfer

@[expose] public section

/-! The exact bridge coupling transfers the Gaussian halfspace decision
to the family indicator. -/

open Filter Set MeasureTheory ProbabilityTheory Finset
open scoped Topology ENNReal RealInnerProductSpace symmDiff

noncomputable section

namespace Diffuse

def g4BadBridge (C : ℝ) (a : Window.Parameters) :
    Set (Finset (Fin a.n) × Vec a.n) :=
  {z | ∃ y ≤ a.n, C*(Real.log (2+(g4Resolution a:ℝ))+bridgeEdgeLog a.n a.r y) <
    |bridgeError a.p z.1 z.2 y|}

theorem G4_coupled_disagreement {a : Window.Parameters} {D : Window.Family a.n}
    (hD : ∀ X ∈ D, X.card = a.d) (C : ℝ) (hC : 0 ≤ C)
    (μ : Measure (Finset (Fin a.n) × Vec a.n))
    (hμ₀ : IsUniformSlice (k := a.d) (μ.map Prod.fst))
    (hμ₁ : μ.map Prod.snd = stdGaussian (Vec a.n))
    (v : Vec a.n) (hv : ‖v‖ = 1) (δ : ℝ) (hδ : 1/2-δ ≤ (D.card:ℝ)/(a.n.choose a.d))
    (hBad : μ (g4BadBridge C a) ≤ ENNReal.ofReal (g4FailureBound C a)) :
    μ.real ((Prod.fst ⁻¹' (D : Set (Finset (Fin a.n)))) ∆ (Prod.snd ⁻¹' g4Halfspace v 0)) ≤
      2*g4FailureBound C a +
        2*(stdGaussian (Vec a.n)).real (g4Section C a D ∆ g4Halfspace v 0)+δ := by
  letI : IsProbabilityMeasure μ := bridge_joint_probability μ hμ₁
  letI : IsProbabilityMeasure (μ.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  let γ := stdGaussian (Vec a.n)
  let R : Set (Finset (Fin a.n) × Vec a.n) := Prod.fst ⁻¹' (D : Set (Finset (Fin a.n)))
  let H := g4Halfspace v 0
  let Q : Set (Finset (Fin a.n) × Vec a.n) := Prod.snd ⁻¹' H
  let E₀ := g4Section C a D
  let B := g4BadBridge C a
  have hR : MeasurableSet R := MeasurableSet.of_discrete.preimage measurable_fst
  have hQ : MeasurableSet Q := (g4Halfspace_measurable v 0).preimage measurable_snd
  have hE₀ : MeasurableSet E₀ := (gaussianSection_isClosed _ _ _ _).measurableSet
  have hRm : μ.real R = (D.card:ℝ)/(a.n.choose a.d) := by
    have hDs : D ⊆ slice a.n a.d := by intro X hX; simp [slice,hD X hX]
    rw [measureReal_def,← Measure.map_apply measurable_fst MeasurableSet.of_discrete,← measureReal_def]
    exact uniform_slice_finset_mass (μ.map Prod.fst) hμ₀ D hDs
  have hmap (S : Set (Vec a.n)) (hS : MeasurableSet S) : μ.real (Prod.snd ⁻¹' S) = γ.real S := by
    rw [measureReal_def,← Measure.map_apply measurable_snd hS,hμ₁]
    rfl
  have hQm : μ.real Q = 1/2 := by
    rw [hmap H (g4Halfspace_measurable v 0)]
    change (stdGaussian (Vec a.n)).real (g4Halfspace v 0) = _
    rw [g4Halfspace_mass v hv,g4_gaussian_cdf_zero]
    norm_num
  have hsub : R \ Q ⊆ B ∪ Prod.snd ⁻¹' (E₀ \ H) := by
    intro z hz
    by_cases hb : z ∈ B
    · exact Or.inl hb
    · right
      refine ⟨⟨z.1,hz.1,fun y hy => ?_⟩,hz.2⟩
      have hh : |bridgeError a.p z.1 z.2 y| ≤
          C*(Real.log (2+(g4Resolution a:ℝ))+bridgeEdgeLog a.n a.r y) :=
        le_of_not_gt (fun h => hb ⟨y,hy,h⟩)
      have he := (abs_le.mp hh).1
      rw [bridgeError_eq_inner] at he
      change g4Sigma a * ⟪prefixVec a.n y,z.2⟫-g4Error C a y ≤ centeredPrefix z.1 a.p y
      unfold centeredPrefix g4Error g4Sigma
      linarith only [he,hC]
  have hle : μ.real (R \ Q) ≤ g4FailureBound C a + γ.real (E₀ ∆ H) := by
    have hbad := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBad
    have hC' : 0 ≤ g4FailureBound C a := mul_nonneg hC (Real.exp_nonneg _)
    rw [ENNReal.toReal_ofReal hC'] at hbad
    have hmass := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
    rw [hmap _ (hE₀.diff (g4Halfspace_measurable v 0))] at hmass
    exact hmass.trans (add_le_add hbad
      (measureReal_mono (fun _ hx => Set.mem_symmDiff.mpr (Or.inl hx))))
  have hd := measureReal_sdiff_add_inter (μ := μ) (s := R) hQ
  have he := measureReal_sdiff_add_inter (μ := μ) (s := Q) hR
  rw [inter_comm Q R] at he
  rw [measureReal_symmDiff_eq hR hQ]
  linarith only [hd,he,hle,hRm,hQm,hδ]

theorem G4_gaussian_agreement (s : Window.Sequence) (hs : s.Base) (C : ℝ) (hC : 0 ≤ C)
    (hLam : Tendsto (fun i => (s.params i).lam) atTop atTop)
    (μ : (i : ℕ) → Measure (Finset (Fin (s.params i).n) × Vec (s.params i).n))
    (v : (i : ℕ) → Vec (s.params i).n)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hCoupled : ∀ᶠ i in atTop, let a := s.params i
        IsUniformSlice (k := a.d) ((μ i).map Prod.fst) ∧
        (μ i).map Prod.snd = stdGaussian (Vec a.n) ∧
        (∀ x ≥ 1, (μ i) {z | ∃ j ≤ a.n, C*(x+bridgeEdgeLog a.n a.r j) <
          |bridgeError a.p z.1 z.2 j|} ≤ ENNReal.ofReal (C*Real.exp (-x))) ∧
        1/2-δ i ≤ ((s.family i).card:ℝ)/(a.n.choose a.d) ∧ ‖v i‖ = 1)
    (hClose : Tendsto (fun i => let a := s.params i
      (stdGaussian (Vec a.n)).real (g4Section C a (s.family i) ∆ g4Halfspace (v i) 0)) atTop (𝓝 0)) :
    Tendsto (fun i => (μ i).real ((Prod.fst ⁻¹' (s.family i : Set (Finset (Fin (s.params i).n)))) ∆
      (Prod.snd ⁻¹' g4Halfspace (v i) 0))) atTop (𝓝 0) := by
  have hh := (((G4_failure_bound_tendsto s C hLam).const_mul 2).add (hClose.const_mul 2)).add hδ
  simp only [mul_zero,add_zero] at hh
  refine tendsto_const_nhds.squeeze' hh (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards [hCoupled,(G4_log_resolution_tendsto s hLam).eventually_ge_atTop 1] with i hi hx
  exact G4_coupled_disagreement (hs.1 i).2.2.2.2.2.1.1 C hC (μ i) hi.1 hi.2.1
    (v i) hi.2.2.2.2 (δ i) hi.2.2.2.1 (hi.2.2.1 _ hx)

end Diffuse
