module

public import Joined.CorrectionEnergy
public import Joined.GaussianMonotone
public import Joined.GaussianShift
public import Joined.Projection
public import Joined.SamplingRate

@[expose] public section

/-! Transferring a conditional bridge coupling to its Gaussian section. -/

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace Diffuse

/-- On the bridge good event and its rate-replacement good event, every
accepted row has its Gaussian vector in the unexpanded section. -/
theorem gaussianSection_coupling_event {M : ℕ} (D : Finset (Finset (Fin M)))
    (a σ σ₀ C x : ℝ) (r : ℕ) :
    let e (y : ℕ) := C * (x + 1 + Real.log (2 + (min y (M-y) : ℕ) / (r : ℝ)))
    let E₀ := gaussianSection D a σ e
    let B₀ := {z : Finset (Fin M) × Vec M | ∃ y ≤ M,
      C * (x + Real.log (2 + (min y (M-y) : ℕ) / (r : ℝ))) <
        |centeredPrefix z.1 a y - σ₀ * inner ℝ (prefixVec M y) z.2|}
    let B₁ := {z : Finset (Fin M) × Vec M | ∃ y ≤ M,
      C < |(σ₀ - σ) * inner ℝ (prefixVec M y) z.2|}
    {z : Finset (Fin M) × Vec M | z.1 ∈ D ∧ z.2 ∉ E₀} ⊆ B₀ ∪ B₁ := by
  intro e E₀ B₀ B₁ z hz
  by_contra hbad
  apply hz.2
  refine ⟨z.1, hz.1, fun y hy => ?_⟩
  obtain ⟨h₀, h₁⟩ := not_or.mp hbad
  let b := inner ℝ (prefixVec M y) z.2
  have h₀' : |centeredPrefix z.1 a y - σ₀ * b| ≤
      C * (x + Real.log (2 + (min y (M-y) : ℕ) / (r : ℝ))) :=
    le_of_not_gt fun h => h₀ ⟨y, hy, h⟩
  have h₁' : |(σ₀ - σ) * b| ≤ C := le_of_not_gt fun h => h₁ ⟨y, hy, h⟩
  have he : C * (x + Real.log (2 + (min y (M - y) : ℕ) / (r : ℝ))) + C = e y := by
    dsimp [e]
    ring
  have h := add_le_add (abs_le.mp h₀').1 (abs_le.mp h₁').1
  change σ * b - e y ≤ centeredPrefix z.1 a y
  linarith

/-- Bounds on the two failure events give the section mass bound,
including the effect of the deterministic Gaussian correction. -/
theorem gaussianSection_mass_from_coupling {M : ℕ} {μ : Measure (Finset (Fin M) × Vec M)}
    [IsProbabilityMeasure μ] (D : Finset (Finset (Fin M))) (a σ σ₀ C x : ℝ) (r : ℕ)
    (h : Vec M) (B : Set (Vec M)) (hB : 0 ∈ B)
    (hγ : μ.map Prod.snd = stdGaussian (Vec M)) :
    let e (y : ℕ) := C * (x + 1 + Real.log (2 + (min y (M-y) : ℕ) / (r : ℝ)))
    let E₀ := gaussianSection D a σ e
    let E := enlargedSection E₀ h B
    let b₀ := μ.real {z | ∃ y ≤ M,
      C * (x + Real.log (2 + (min y (M-y) : ℕ) / (r : ℝ))) <
        |centeredPrefix z.1 a y - σ₀ * inner ℝ (prefixVec M y) z.2|}
    let b₁ := μ.real {z | ∃ y ≤ M, C < |(σ₀ - σ) * inner ℝ (prefixVec M y) z.2|}
    (μ.map Prod.fst).real D ≤ (stdGaussian (Vec M)).real E₀ + b₀ + b₁ ∧
      (μ.map Prod.fst).real D ≤ (stdGaussian (Vec M)).real E +
        b₀ + b₁ + Real.sqrt (Real.exp (‖h‖^2) - 1) := by
  intro e E₀ E b₀ b₁
  let γ := stdGaussian (Vec M)
  have hE₀ := gaussianSection_isClosed D a σ e
  have hsub : Prod.fst ⁻¹' (↑D : Set (Finset (Fin M))) ⊆
      (Prod.snd ⁻¹' E₀) ∪ {z : Finset (Fin M) × Vec M | z.1 ∈ D ∧ z.2 ∉ E₀} := by
    intro z hz
    by_cases hg : z.2 ∈ E₀
    · exact Or.inl hg
    · exact Or.inr ⟨hz,hg⟩
  have hg : μ.real (Prod.snd ⁻¹' E₀) = γ.real E₀ := by
    rw [measureReal_def, ← Measure.map_apply measurable_snd hE₀.measurableSet, hγ]
    rfl
  have hμ : (μ.map Prod.fst).real D = μ.real (Prod.fst ⁻¹' (D : Set (Finset (Fin M)))) := by
    rw [measureReal_def, Measure.map_apply measurable_fst MeasurableSet.of_discrete]
    rfl
  have hf : μ.real {z : Finset (Fin M) × Vec M | z.1 ∈ D ∧ z.2 ∉ E₀} ≤ b₀ + b₁ :=
    (measureReal_mono (gaussianSection_coupling_event D a σ σ₀ C x r)).trans (measureReal_union_le _ _)
  have hbound := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  rw [← hμ, hg] at hbound
  have hfirst : (μ.map Prod.fst).real D ≤ γ.real E₀ + b₀ + b₁ := by linarith
  refine ⟨hfirst, ?_⟩
  have hsub' : (fun z : Vec M => z - h) '' E₀ ⊆ E := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,hz,0,hB,by simp⟩
  have hm : MeasurableSet ((fun z : Vec M => z - h) '' E₀) := by
    have he : (fun z : Vec M => z - h) '' E₀ = (fun z : Vec M => z + h) ⁻¹' E₀ := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        simpa using hx
      · intro hz
        exact ⟨z+h,hz,by simp⟩
    rw [he]
    exact hE₀.measurableSet.preimage (by fun_prop)
  have hshift := stdGaussian_translate_mass_diff_le (-h)
    ((fun z : Vec M => z - h) '' E₀) hm
  have hsame : (γ.map (fun z => z + -h)).real ((fun z : Vec M => z - h) '' E₀) = γ.real E₀ := by
    rw [measureReal_def, Measure.map_apply (by fun_prop) hm]
    congr 2
    ext z
    change (z - h) ∈ (fun z : Vec M => z - h) '' E₀ ↔ z ∈ E₀
    constructor
    · rintro ⟨x,hx,he⟩
      exact (sub_left_injective he) ▸ hx
    · intro hz
      exact Set.mem_image_of_mem _ hz
  change |(γ.map (fun z => z + -h)).real ((fun z : Vec M => z - h) '' E₀) -
    γ.real ((fun z : Vec M => z - h) '' E₀)| ≤ _ at hshift
  rw [hsame, norm_neg] at hshift
  have hdom := measureReal_mono (μ := γ) hsub'
  linarith [(abs_le.mp hshift).2]

end Diffuse
