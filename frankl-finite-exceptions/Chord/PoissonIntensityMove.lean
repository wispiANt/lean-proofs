module

public import Chord.PoissonIntensityScaling
public import Chord.PoissonSignedDerivative

@[expose] public section

/-! A finite truncated intensity can be exchanged for an atom while the
remaining, possibly infinite, intensity stays fixed. -/

open Filter Set MeasureTheory ProbabilityTheory
open scoped MeasureTheory ENNReal Topology

namespace Chord

noncomputable def exchangedIntensity (ξ η : Measure ℝ) (w a t : ℝ) : Measure ℝ :=
  (ξ+ENNReal.ofReal (1-t) • η)+ENNReal.ofReal (t*a) • Measure.dirac w

theorem exists_exchangedPoissonLaw (P ξ η : Measure ℝ) [IsProbabilityMeasure P]
    [IsFiniteMeasure η] (hη₀ : η ≠ 0)
    (hξ : Integrable (fun x : ℝ => x) ξ) (hη : Integrable (fun x : ℝ => x) η)
    (hsξ : ∀ᵐ x ∂ξ, x ∈ Ioc (0 : ℝ) 1) (hsη : ∀ᵐ x ∂η, x ∈ Ioc (0 : ℝ) 1)
    {c a w : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hw : w ∈ Ioc (0 : ℝ) 1)
    (hP : PoissonSum P c (ξ+η) id) {A : Set ℝ} (hA : MeasurableSet A) :
    ∃ Q : ℝ → Measure ℝ,
      (∀ t, IsProbabilityMeasure (Q t)) ∧ Q 0 = P ∧
      (∀ t ∈ Icc 0 1, PoissonSum (Q t) c (exchangedIntensity ξ η w a t) id) ∧
      (letI := normalizedMarks_isProbability η hη₀
       HasDerivWithinAt (fun t : ℝ => (Q t).real A)
        (c*a*((P ∗ Measure.dirac w).real A-P.real A) -
          (c*η.real univ)*((P ∗ normalizedMarks η).real A-P.real A)) (Ici 0) 0) := by
  let := normalizedMarks_isProbability η hη₀
  let ζ (t : ℝ) := ξ+ENNReal.ofReal (1-t) • η
  have hζ (t : ℝ) : Integrable (fun x : ℝ => x) (ζ t) := by
    apply hξ.add_measure
    exact hη.smul_measure ENNReal.ofReal_ne_top
  have hsζ (t : ℝ) : ∀ᵐ x ∂ζ t, x ∈ Ioc (0 : ℝ) 1 :=
    ae_add_measure_iff.mpr ⟨hsξ,Measure.ae_smul_measure hsη _⟩
  choose B hBprob hB using fun t : ℝ => exists_PoissonSum_law hc (hζ t) (hsζ t)
  let (t : ℝ) : IsProbabilityMeasure (B t) := hBprob t
  let h (t : ℝ) := ENNReal.ofReal (t*a) • Measure.dirac w
  let Q (t : ℝ) := B t ∗ compoundPoissonLaw (c*(t*a)).toNNReal (Measure.dirac w)
  have hQ (t : ℝ) : IsProbabilityMeasure (Q t) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable
      (fun y : ℝ × ℝ => y.1+y.2)).aemeasurable).mpr inferInstance
  have hH : ∀ᵐ x ∂Measure.dirac w, 0 ≤ x := by simp [hw.1.le]
  have hH' (t : ℝ) : Integrable (fun x : ℝ => x) (h t) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hNew (t : ℝ) (ht : 0 ≤ t) : PoissonSum (Q t) c (exchangedIntensity ξ η w a t) id :=
    poissonSum_conv_intensity_add (hζ t) (hH' t) ((hsζ t).mono fun _ h => h.1.le)
      (Measure.ae_smul_measure hH _) (hB t) (compoundPoissonLaw_poissonSum_atom hw.1.le hc (mul_nonneg ht ha))
  have hD (t : ℝ) (ht : t ∈ Icc 0 1) :
      P = B t ∗ compoundPoissonLaw ((c*η.real univ)*t).toNNReal (normalizedMarks η) := by
    let R := compoundPoissonLaw ((c*η.real univ)*t).toNNReal (normalizedMarks η)
    have hR : PoissonSum R c (ENNReal.ofReal t • η) id := by
      rw [show R = compoundPoissonLaw (t*(c*η.real univ)).toNNReal (normalizedMarks η) by rw [mul_comm t]]
      exact compoundPoissonLaw_poissonSum_scaledFinite η hη₀ (hsη.mono fun _ h => ⟨h.1.le,h.2⟩) hc ht.1
    have htη : Integrable (fun x : ℝ => x) (ENNReal.ofReal t • η) := hη.smul_measure ENNReal.ofReal_ne_top
    have hsη' : ∀ᵐ x ∂ENNReal.ofReal t • η, 0 ≤ x :=
      Measure.ae_smul_measure (hsη.mono fun _ h => h.1.le) _
    have hsum : ζ t + ENNReal.ofReal t • η = ξ+η := by
      dsimp [ζ]
      rw [add_assoc,← add_smul,← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1,sub_add_cancel,
        ENNReal.ofReal_one,one_smul]
    have hR' := poissonSum_conv_intensity_add (hζ t) htη ((hsζ t).mono fun _ h => h.1.le)
      hsη' (hB t) hR
    rw [hsum] at hR'
    haveI : IsProbabilityMeasure (B t ∗ R) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable
        (fun y : ℝ × ℝ => y.1+y.2)).aemeasurable).mpr inferInstance
    apply ext_of_laplace_eq hP.2.1 hR'.2.1
    intro n
    exact (hP.2.2 n (Nat.cast_nonneg _)).trans (hR'.2.2 n (Nat.cast_nonneg _)).symm
  have hQ₀ : Q 0 = P := by
    have h := hD 0 ⟨le_rfl,zero_le_one⟩
    have h₀' := hNew 0 le_rfl
    have hh : exchangedIntensity ξ η w a 0 = ξ+η := by simp [exchangedIntensity]
    rw [hh] at h₀'
    let := hQ 0
    apply ext_of_laplace_eq h₀'.2.1 hP.2.1
    intro n
    exact (h₀'.2.2 n (Nat.cast_nonneg _)).trans (hP.2.2 n (Nat.cast_nonneg _)).symm
  refine ⟨Q,hQ,hQ₀,fun t ht => hNew t ht.1,?_⟩
  apply hasDerivWithinAt_cutoff_of_signed_variation P (normalizedMarks η) (Measure.dirac w)
    (mul_nonneg hc measureReal_nonneg) (mul_nonneg hc ha) hA Q (by rw [hQ₀])
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [hnear] with t ht
  refine ⟨B t,hBprob t,hD t (Ioo_subset_Icc_self ht),?_⟩
  dsimp [Q]
  congr 2
  ring

end Chord
