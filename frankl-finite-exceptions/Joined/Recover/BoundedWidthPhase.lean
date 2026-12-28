module

public import Joined.Recover.BoundedWidthModel
public import Joined.Recover.GridJumpMass
public import Joined.Recover.JumpCompact
public import Joined.Recover.PoissonBoundedPhase
public import Joined.Recover.SectionSubsequence

@[expose] public section

open Set Filter Finset MeasureTheory ProbabilityTheory Diffuse
open scoped Topology ENNReal NNReal

namespace Window.Recover

/-- With bounded price variance, the score law reaches the equality
case of §5.1 after passing to a further subsequence. -/
theorem bounded_width_phase_on (s : Sequence) (hs : s.Base) {lam₀ : ℝ} (hCase : CaseS s lam₀)
    {σ : SectionSpec s} (P : SectionPricing s σ) (hB : Tendsto σ.B atTop atTop)
    (hCorrection : Tendsto P.correction atTop (𝓝 0)) (hMax : PoissonMaximum)
    (hModel : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ i in atTop,
      sliceFamilyMass (s.params i) (s.family i) ≤ (P.model i : Measure ℝ).real (Iic (P.threshold i))+e i)
    {f : ℕ → ℕ} (hf : StrictMono f) {M : ℝ} (hP : ∀ i, P.scale (f i) ≤ M) :
    ∃ (g : ℕ → ℕ) (κ₀ : FiniteMeasure ℝ), StrictMono g ∧ lam₀ ≤ Real.log 2 ∧
      (κ₀ : Measure ℝ) = ENNReal.ofReal lam₀ • Measure.dirac 1 ∧
      Tendsto (P.jumps ∘ (f ∘ g)) atTop (𝓝 κ₀) := by
  have hNon (i : ℕ) : 0 ≤ P.scale i := Real.sqrt_nonneg _
  have hM : 0 ≤ M := (hNon _).trans (hP 0)
  let C : ℝ≥0 := ⟨M^2,sq_nonneg _⟩
  have hBound (i : ℕ) : (P.jumps (f i)).mass ≤ C := by
    apply NNReal.coe_le_coe.mp
    rw [P.jumps_mass]
    exact pow_le_pow_left₀ (hNon _) (hP i) 2
  obtain ⟨κ₀,μ₀,g,hg,hκ₀,hLaw,hκT,hμT⟩ :=
    bounded_jump_law_subsequence (P.jumps ∘ f) (P.model ∘ f) C hBound
      (fun i => P.jumps_support (f i)) (fun _ => poissonGrid_isJumpLaw _ _ _)
  let j := f ∘ g
  have hj : StrictMono j := hf.comp hg
  have hT : Tendsto (P.threshold ∘ j) atTop (𝓝 (-lam₀)) := by
    have hCorr : Tendsto (P.correction ∘ j) atTop (𝓝 0) := hCorrection.comp hj.tendsto_atTop
    have hProd : Tendsto (fun i => P.correction (j i)*P.scale (j i)) atTop (𝓝 0) := by
      apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
      have h := ((tendsto_zero_iff_abs_tendsto_zero _).mp hCorr).mul_const M
      simp only [zero_mul] at h
      refine squeeze_zero (fun i => abs_nonneg _) (fun i => ?_) h
      change |P.correction (j i)*P.scale (j i)| ≤ |P.correction (j i)| * M
      rw [abs_mul,abs_of_nonneg (hNon _)]
      exact mul_le_mul_of_nonneg_left (hP (g i)) (abs_nonneg _)
    have hInv : Tendsto (fun i => 4/(σ.B (j i) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (4 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp (hB.comp hj.tendsto_atTop))
    have hLam := (hCase.2.comp hj.tendsto_atTop).neg
    change Tendsto (fun i => -(s.params (j i)).lam+4/(σ.B (j i) : ℝ)+
      P.correction (j i)*P.scale (j i)) atTop (𝓝 (-lam₀))
    simpa only [add_zero,Function.comp_apply] using (hLam.add hInv).add hProd
  obtain ⟨e,he,hE⟩ := hModel
  have hLower (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in atTop, max (Real.exp (-lam₀)) (1/2)-ε ≤
        (P.model (j i) : Measure ℝ).real (Iic (P.threshold (j i))) := by
    have hL := bounded_width_lower_benchmark s hs hCase (ε/2) (by positivity)
    filter_upwards [hj.tendsto_atTop.eventually hL,hj.tendsto_atTop.eventually hE,
      (he.comp hj.tendsto_atTop).eventually_lt_const (show 0 < ε/2 by positivity)] with i hL hE hε'
    have hε'' : e (j i) < ε/2 := hε'
    linarith only [hL,hE,hε'']
  have hlam : 0 < lam₀ := by linarith only [hCase.1]
  obtain ⟨hPhase,hDirac⟩ := bounded_width_poisson_phase hMax hlam hκ₀ hLaw
    (P.model ∘ j) (P.threshold ∘ j) hμT hT hLower
  exact ⟨g,κ₀,hg,hPhase,hDirac,hκT⟩

end Window.Recover
