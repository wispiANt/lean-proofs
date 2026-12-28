module

public import Joined.G4BenchmarkMass
public import Joined.G4CarrierHalfspace

@[expose] public section

/-! The exact bridge, benchmark, and deterministic correction give the
mass needed for the Gaussian stability argument. -/

open Filter Set MeasureTheory ProbabilityTheory Finset
open scoped Topology ENNReal RealInnerProductSpace symmDiff

noncomputable section

namespace Diffuse

def g4FailureBound (C : ℝ) (a : Window.Parameters) : ℝ :=
  C*Real.exp (-Real.log (2+(g4Resolution a:ℝ)))

def g4ShiftBound (C : ℝ) (a : Window.Parameters) : ℝ :=
  Real.sqrt (Real.exp (‖g4Shift C a‖^2)-1)

theorem G4_log_resolution_tendsto (s : Window.Sequence)
    (hLam : Tendsto (fun i => (s.params i).lam) atTop atTop) :
    Tendsto (fun i => Real.log (2+(g4Resolution (s.params i):ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_mono
    (fun _ => le_add_of_nonneg_left (by norm_num))
    (tendsto_natCast_atTop_atTop.comp (G4_resolution_tendsto s hLam)))

theorem G4_failure_bound_tendsto (s : Window.Sequence) (C : ℝ)
    (hLam : Tendsto (fun i => (s.params i).lam) atTop atTop) :
    Tendsto (fun i => g4FailureBound C (s.params i)) atTop (𝓝 0) := by
  simpa only [g4FailureBound,mul_zero,Function.comp_apply] using
    (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (G4_log_resolution_tendsto s hLam))).const_mul C

theorem G4_shift_bound_tendsto (s : Window.Sequence) (hs : s.Base) (C : ℝ)
    (hLam : Tendsto (fun i => (s.params i).lam) atTop atTop) :
    Tendsto (fun i => g4ShiftBound C (s.params i)) atTop (𝓝 0) := by
  simpa only [g4ShiftBound,Function.comp_apply,zero_pow (by decide : (2:ℕ) ≠ 0),Real.exp_zero,sub_self,Real.sqrt_zero] using
    ((Real.continuous_exp.continuousAt.tendsto.comp ((G4_shift_tendsto s hs C hLam).pow 2)).sub_const 1).sqrt

theorem G4_section_mass_bound {a : Window.Parameters} {D : Window.Family a.n}
    (hD : ∀ X ∈ D, X.card = a.d) (C : ℝ) (hC : 0 ≤ C)
    (μ : Measure (Finset (Fin a.n) × Vec a.n))
    (hμ₀ : IsUniformSlice (k := a.d) (μ.map Prod.fst))
    (hμ₁ : μ.map Prod.snd = stdGaussian (Vec a.n))
    (x : ℝ) (hx : x = Real.log (2+(g4Resolution a:ℝ)))
    (hgood : μ {z | ∃ j ≤ a.n, C*(x+bridgeEdgeLog a.n a.r j) <
             |bridgeError a.p z.1 z.2 j|} ≤ ENNReal.ofReal (C*Real.exp (-x))) :
    (D.card:ℝ)/(a.n.choose a.d) ≤
      (stdGaussian (Vec a.n)).real (g4Section C a D)+g4FailureBound C a ∧
    (D.card:ℝ)/(a.n.choose a.d) ≤
      (stdGaussian (Vec a.n)).real (g4Carrier C a D)+g4FailureBound C a+g4ShiftBound C a := by
  letI : IsProbabilityMeasure μ := bridge_joint_probability μ hμ₁
  letI : IsProbabilityMeasure (μ.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hDs : D ⊆ slice a.n a.d := by
    intro X hX
    simp [slice,hD X hX]
  have hμD := uniform_slice_finset_mass (μ.map Prod.fst) hμ₀ D hDs
  have hB : 0 ∈ g4Ball a := by simp [g4Ball]
  have h := gaussianSection_mass_from_coupling D a.p (g4Sigma a) (g4Sigma a) C x a.r
    (g4Shift C a) (g4Ball a) hB hμ₁
  dsimp only at h
  have hbad : μ.real {z | ∃ y ≤ a.n, C*(x+bridgeEdgeLog a.n a.r y) <
      |bridgeError a.p z.1 z.2 y|} ≤ g4FailureBound C a := by
    unfold g4FailureBound
    rw [← hx]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hgood).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hC (Real.exp_nonneg _)))
  have he : {z : Finset (Fin a.n) × Vec a.n | ∃ y ≤ a.n,
      C < |(g4Sigma a-g4Sigma a)*inner ℝ (prefixVec a.n y) z.2|} = ∅ := by
    ext z
    simp [not_lt.mpr hC]
  have hb (X : Finset (Fin a.n)) (v : Vec a.n) (y : ℕ) :
      centeredPrefix X a.p y - g4Sigma a * inner ℝ (prefixVec a.n y) v =
        bridgeError a.p X v y := (bridgeError_eq_inner _ _ _ _).symm
  simp_rw [hb] at h
  rw [he,measureReal_empty,add_zero,add_zero,hμD] at h
  subst x
  exact ⟨h.1.trans (add_le_add le_rfl hbad),h.2.trans (add_le_add (add_le_add le_rfl hbad) le_rfl)⟩

theorem G4_carrier_approximation (s : Window.Sequence) (hs : s.Base)
    (hLam : Tendsto (fun i => (s.params i).lam) atTop atTop)
    (hZ : Tendsto (fun i => (s.params i).Z) atTop (𝓝 0)) :
    ∃ C > 0, ∃ μ : (i : ℕ) → Measure (Finset (Fin (s.params i).n) × Vec (s.params i).n),
      ∃ v : (i : ℕ) → Vec (s.params i).n, ∃ δ : ℕ → ℝ,
        Tendsto δ atTop (𝓝 0) ∧
        (∀ᶠ i in atTop, let a := s.params i
          let D := s.family i
          IsUniformSlice (k := a.d) ((μ i).map Prod.fst) ∧
          (μ i).map Prod.snd = stdGaussian (Vec a.n) ∧
          (∀ x ≥ 1, (μ i) {z | ∃ j ≤ a.n, C*(x+bridgeEdgeLog a.n a.r j) <
             |bridgeError a.p z.1 z.2 j|} ≤ ENNReal.ofReal (C*Real.exp (-x))) ∧
          1/2-δ i ≤ (D.card:ℝ)/(a.n.choose a.d) ∧
          1/2-δ i ≤ (stdGaussian (Vec a.n)).real (g4Section C a D) ∧
          ‖v i‖ = 1 ∧ Monotone (v i).ofLp ∧ ∑ j, v i j = 0) ∧
        Tendsto (fun i => let a := s.params i
          (stdGaussian (Vec a.n)).real
            (g4Carrier C a (s.family i) ∆ {x | 0 < ⟪v i,x⟫})) atTop (𝓝 0) := by
  obtain ⟨C,hC,μ,hμ⟩ := G4_bridge_laws s hs
  obtain ⟨K,hK,hKlim⟩ := G4_benchmark_mass s hs hZ
  let m (i : ℕ) : ℝ := ((Window.block (s.params i) (K i)).card:ℝ)/
    ((s.params i).n.choose (s.params i).d)
  let δ (i : ℕ) : ℝ := |m i-1/2|+g4FailureBound C (s.params i)+g4ShiftBound C (s.params i)+1/((i:ℝ)+1)
  have hδ (i : ℕ) : 0 < δ i := by
    unfold δ g4FailureBound g4ShiftBound
    positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have hm := (hKlim.sub_const (1/2)).abs
    rw [sub_self,abs_zero] at hm
    have ht := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1).comp (tendsto_add_atTop_nat 1)
    simpa only [δ, m, Function.comp_apply,Nat.cast_add,Nat.cast_one,add_zero] using
      (((hm.add (G4_failure_bound_tendsto s C hLam)).add (G4_shift_bound_tendsto s hs C hLam)).add ht)
  have hMass : ∀ᶠ i in atTop, let a := s.params i
      1/2-δ i ≤ ((s.family i).card:ℝ)/(a.n.choose a.d) ∧
      1/2-δ i ≤ (stdGaussian (Vec a.n)).real (g4Section C a (s.family i)) ∧
      1/2-δ i ≤ (stdGaussian (Vec a.n)).real (g4Carrier C a (s.family i)) := by
    filter_upwards [hμ,hK,(G4_log_resolution_tendsto s hLam).eventually_ge_atTop 1] with i hi hKi hx
    let a := s.params i
    let D := s.family i
    let x := Real.log (2+(g4Resolution a:ℝ))
    have hb := (hs.1 i).2.2.2.2.2.2 (K i) hKi.le
    have hle : m i ≤ (D.card:ℝ)/(a.n.choose a.d) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hb) (by positivity)
    have ⟨h₁,h₂⟩ := G4_section_mass_bound (hs.1 i).2.2.2.2.2.1.1
      C hC.le (μ i) hi.1 hi.2.1 x rfl (hi.2.2 x hx)
    change m i ≤ ((s.family i).card:ℝ)/((s.params i).n.choose (s.params i).d) at hle
    have hd := neg_abs_le (m i-1/2)
    have he : 0 ≤ g4ShiftBound C (s.params i) := Real.sqrt_nonneg _
    have hf : 0 ≤ (1:ℝ)/((i:ℝ)+1) := by positivity
    have hg : 0 ≤ g4FailureBound C (s.params i) := mul_nonneg hC.le (Real.exp_nonneg _)
    change 1/2-δ i ≤ _ ∧ 1/2-δ i ≤ _ ∧ 1/2-δ i ≤ _
    dsimp only [δ]
    exact ⟨by linarith only [hle,hd,he,hf,hg],by linarith only [h₁,hle,hd,he,hf],
      by linarith only [h₂,hle,hd,hf]⟩
  obtain ⟨v,hv,hvlim⟩ := G4_mono_carrier_halfspace s hs C hC.le hLam δ hδ hδlim
    (hMass.mono fun _ h => h.2.2)
  exact ⟨C,hC,μ,v,δ,hδlim,by
    filter_upwards [hμ,hMass,hv] with i hi hm hv
    exact ⟨hi.1,hi.2.1,hi.2.2,hm.1,hm.2.1,hv⟩,hvlim⟩

end Diffuse
