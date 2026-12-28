module

public import Joined.Recover.LogWidthCarrierMono
public import Joined.Recover.LogWidthCoupledMass
public import Joined.Recover.LogWidthGaussianSections
public import Joined.Recover.LogWidthRelativeScale

@[expose] public section

open MeasureTheory ProbabilityTheory Diffuse
open scoped Pointwise symmDiff

namespace Window.Recover

/-- A rowwise form of the last five steps of §9, after choosing the cut
and its error and distance scales. -/
theorem log_width_finite (a : Parameters) (ha : a.Valid) (D : Family a.n)
    (hSlice : D ⊆ Window.slice a.n a.d) {K : ℕ} (hm : 0 < width a K) (hmn : width a K < a.n)
    (hDom : (block a K).card ≤ D.card)
    {σ β B F : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hZ : 0 < a.Z) (hδ : β^(3/4 : ℝ)*a.Z ≤ 1)
    (error : ℕ → ℝ) (μ : Measure (Row a.n × Vec a.n)) [IsProbabilityMeasure μ]
    (hμ₁ : μ.map Prod.fst = sliceMeasure a) (hμ₂ : μ.map Prod.snd = stdGaussian (Vec a.n))
    (hSliceμ : μ.real {x | x.1 ∉ Window.slice a.n a.d} = 0)
    (hBad : μ.real (bridgeBad a σ error) ≤ B*β*a.Z*(1+a.Z)*HalfBound.Phi (-a.Z))
    {h : ℝ} (hh : 0 ≤ h) (hhZ : a.Z*h ≤ 1)
    (hCenter :
      let den := σ*‖prefixVec a.n (width a K)‖
      |((K : ℝ)-a.p*width a K)/den+a.Z| + error (width a K)/den ≤ h)
    (hSliver : 2*Real.exp 3*h ≤ F*β*a.Z)
    (hUpper : let E := logWidthCarrier a D σ error
      (stdGaussian (Vec a.n)).real
        (E+transverseBall (unitPrefix a.n (width a K)) (β^(3/4 : ℝ)*a.Z))
        ≤ HalfBound.Phi (-a.Z+h))
    (hSmall : (B+F)*β*a.Z*(1+a.Z) ≤ 1/2) :
    (relDistance D (block a K) : ℝ) ≤
      2*(46*B+44*F)*β^(1/4 : ℝ)*(1+a.Z)*(block a K).card := by
  let m := width a K
  let Z := a.Z
  let u := unitPrefix a.n m
  let γ := stdGaussian (Vec a.n)
  let Φ := HalfBound.Phi (-Z)
  let b := B*β*Z*(1+Z)*Φ
  let f := F*β*Z*(1+Z)*Φ
  let d := β^(3/4 : ℝ)*Z
  let E₀ := logWidthCarrier a D σ error
  let E₁ := E₀+transverseBall u d
  let T₀ : Set (Vec a.n) := {g | inner ℝ u g ≤ -Z}
  let ED : Set (Row a.n × Vec a.n) := Prod.fst ⁻¹' (D : Set (Row a.n))
  let E : Set (Row a.n × Vec a.n) := Prod.snd ⁻¹' E₀
  let E' : Set (Row a.n × Vec a.n) := Prod.snd ⁻¹' E₁
  let T : Set (Row a.n × Vec a.n) := Prod.snd ⁻¹' T₀
  let C : Set (Row a.n × Vec a.n) := Prod.fst ⁻¹' (block a K : Set (Row a.n))
  have hd : 0 < d := mul_pos (Real.rpow_pos_of_pos hβ _) hZ
  have hΦ : 0 < Φ := HalfBound.Phi_pos _
  have hT : μ.real T = Φ := bridge_coupled_halfspace_mass μ hμ₂ u (unitPrefix_norm hm hmn) (-Z)
  have hC : μ.real (T ∆ C) ≤ b+f := by
    have h₁ := bridge_coupled_block_mass K hσ hm hmn error μ hSliceμ hμ₂ hZ.le hh hhZ hBad hCenter
    refine h₁.trans (add_le_add_right ?_ _)
    have hs := mul_le_mul_of_nonneg_right hSliver (show 0 ≤ (1+Z)*Φ by positivity)
    nlinarith only [hs]
  have hSliv := gaussian_tail_sliver hZ.le hh hhZ
  have hf : 2*Real.exp 3*h*(1+Z)*Φ ≤ f := by
    have hs := mul_le_mul_of_nonneg_right hSliver (show 0 ≤ (1+Z)*Φ by positivity)
    nlinarith only [hs]
  have hE₀ : IsClosed E₀ := logWidthCarrier_closed a D σ error
  have hE₁ : IsClosed E₁ := hE₀.add_right_of_isCompact (transverseBall_compact u d)
  have hT₀ : MeasurableSet T₀ := measurableSet_le (by fun_prop) measurable_const
  have hLaw (S : Set (Vec a.n)) (hS : MeasurableSet S) :
      μ.real (Prod.snd ⁻¹' S) = γ.real S := by
    unfold Measure.real
    rw [← Measure.map_apply measurable_snd hS,hμ₂]
  have hLawD (S : Family a.n) (hS : S ⊆ Window.slice a.n a.d) :
      μ.real (Prod.fst ⁻¹' (S : Set (Row a.n))) = (S.card : ℝ)/a.n.choose a.d := by
    rw [← slice_measure_card a S hS]
    unfold sliceFamilyMass Measure.real
    rw [← Measure.map_apply measurable_fst MeasurableSet.of_discrete,hμ₁]
  have hBlock : block a K ⊆ Window.slice a.n a.d := Finset.filter_subset _ _
  have hCdom : μ.real C ≤ μ.real ED := by
    rw [hLawD _ hBlock,hLawD _ hSlice]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hDom) (Nat.cast_nonneg _)
  have hEUpper : μ.real E' ≤ μ.real T+f := by
    rw [hT,hLaw _ hE₁.measurableSet]
    change γ.real E₁ ≤ _
    have hh₁ := HalfBound.strictMono_Phi.monotone (show -Z-h ≤ -Z by linarith only [hh])
    linarith only [hUpper,hSliv,hf,hh₁]
  have hRound := gaussian_carrier_rounding (z := -Z) u (unitPrefix_norm hm hmn) hE₀ hd hδ
    (log_width_carrier_anti a D hσ.le error hm hmn)
  change γ.real (E₀ ∆ T₀) ≤ 20/d*(γ.real E₁-γ.real E₀)+|γ.real E₀-γ.real T₀| at hRound
  rw [← hLaw _ (hE₀.measurableSet.symmDiff hT₀),← hLaw _ hE₁.measurableSet,
    ← hLaw _ hE₀.measurableSet,← hLaw _ hT₀] at hRound
  have hPre : Prod.snd ⁻¹' (E₀ ∆ T₀) = E ∆ T := rfl
  rw [hPre] at hRound
  have hSub : E ⊆ E' := fun x hx =>
    Set.mem_add.mpr ⟨x.2,hx,0,by simp [transverseBall,Metric.mem_closedBall,hd.le],by simp⟩
  have hCombined := log_width_combine μ (D := ED) (C := C) (E := E) (E' := E') (T := T)
    (MeasurableSet.of_discrete.preimage measurable_fst) (MeasurableSet.of_discrete.preimage measurable_fst)
    (hE₀.measurableSet.preimage measurable_snd) (hT₀.preimage measurable_snd)
    hSub hCdom (show 0 ≤ 20/d by positivity) hBad
    (log_width_coupling_event a D σ error) hC hEUpper hRound
  have hSymm := bridge_family_symmDiff_mass a D (block a K) hSlice hBlock μ hμ₁
  change μ.real (ED ∆ C) = _ at hSymm
  have hRel := log_width_quarter_scale hβ hZ hΦ.le hB hF hδ
    (show b ≤ B*β*Z*(1+Z)*Φ from le_rfl) (show f ≤ F*β*Z*(1+Z)*Φ from le_rfl)
    (show μ.real (ED ∆ C) ≤ (40/d+6)*b+(40/d+4)*f from hCombined.trans_eq (by ring))
  have hCBench : Φ/2 ≤ μ.real C := by
    have hAbs := abs_measureReal_sub_le_measureReal_symmDiff (μ := μ) (s := T) (t := C)
      (hT₀.preimage measurable_snd).nullMeasurableSet
      (MeasurableSet.of_discrete.preimage measurable_fst).nullMeasurableSet
    have h := (le_abs_self (μ.real T-μ.real C)).trans (hAbs.trans hC)
    rw [hT] at h
    have hbf : b+f ≤ Φ/2 := by
      have hs := mul_le_mul_of_nonneg_right hSmall hΦ.le
      dsimp only [b,f,Z]
      nlinarith only [hs]
    linarith only [h,hbf]
  have h := log_width_relative_budget hβ.le hZ.le (show 0 ≤ 46*B+44*F by positivity) hCBench hRel
  rw [hSymm,hLawD _ hBlock] at h
  have hDen : (0 : ℝ) < a.n.choose a.d := by
    exact_mod_cast Nat.choose_pos ((Nat.le_add_left _ _).trans ha.2.2)
  rw [← mul_div_assoc] at h
  exact (div_le_div_iff_of_pos_right hDen).mp h

end Window.Recover
