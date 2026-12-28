module

public import Chord.TiltCutoffFubini
public import Chord.TiltDerivative
public import Chord.TiltCovariance

@[expose] public section

/-! Weighted cutoff numerators used in the iid tilt. -/

open MeasureTheory ProbabilityTheory

namespace Chord

theorem iidSum_ae_mem {d : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ y ∂Measure.pi (fun _ : Fin d => μ), (∑ j, y j) ∈ Set.Icc (0 : ℝ) d := by
  have hp (i : Fin d) : ∀ᵐ y ∂Measure.pi (fun _ : Fin d => μ), y i ∈ Set.Icc (0 : ℝ) 1 :=
    (measurePreserving_eval (fun _ : Fin d => μ) i).quasiMeasurePreserving.ae hμ
  filter_upwards [ae_all_iff.mpr hp] with y hy
  refine ⟨Finset.sum_nonneg (fun i _ => (hy i).1), ?_⟩
  calc
    ∑ j, y j ≤ ∑ _j : Fin d, (1 : ℝ) := Finset.sum_le_sum fun j _ => (hy j).2
    _ = d := by simp

theorem iidSumLaw_ae_mem {d : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ y ∂iidSumLaw d μ, y ∈ Set.Icc (0 : ℝ) d :=
  (ae_map_iff (measurable_iidSum d).aemeasurable measurableSet_Icc).2 (iidSum_ae_mem μ hμ)

noncomputable def expCutoff (ρ : Measure ℝ) (s b : ℝ) : ℝ :=
  ∫ t in Set.Iic b, Real.exp (s*t) ∂ρ

theorem measurable_expCutoff (ρ : Measure ℝ) [IsFiniteMeasure ρ] (s : ℝ) :
    Measurable (expCutoff ρ s) := by
  let B := {p : ℝ × ℝ | p.2 ≤ p.1}
  let f := B.indicator (fun p => Real.exp (s*p.2))
  have hB : MeasurableSet B := measurableSet_le measurable_snd measurable_fst
  have hf : Measurable f := (by fun_prop : Measurable (fun p : ℝ × ℝ => Real.exp (s*p.2))).indicator hB
  convert (hf.stronglyMeasurable.integral_prod_right' (ν := ρ)).measurable using 1
  funext b
  rw [expCutoff, ← integral_indicator measurableSet_Iic]
  rfl

theorem integrable_exp_cutoff_weight (μ ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (s b : ℝ) {f : ℝ → ℝ} (hf : Integrable f μ) (hf₀ : 0 ≤ᵐ[μ] f)
    (hg : Integrable (fun t => Real.exp (s*t)) ρ) :
    Integrable (fun z => f z*expCutoff ρ s (b-z)) μ := by
  have hmeasure : Measurable (fun z : ℝ => expCutoff ρ s (b-z)) :=
    (measurable_expCutoff ρ s).comp (by fun_prop : Measurable (fun z : ℝ => b-z))
  have hp (z : ℝ) : 0 ≤ expCutoff ρ s (b-z) := integral_nonneg fun _ => (Real.exp_pos _).le
  have hu (z : ℝ) : expCutoff ρ s (b-z) ≤ ∫ t, Real.exp (s*t) ∂ρ := by
    rw [expCutoff, ← integral_indicator measurableSet_Iic]
    apply integral_mono ((hg.indicator measurableSet_Iic)) hg
    intro t
    by_cases ht : t ∈ Set.Iic (b-z)
    · rw [Set.indicator_of_mem ht]
    · exact (Set.indicator_of_notMem ht _).trans_le (Real.exp_pos _).le
  apply (hf.mul_const (∫ t, Real.exp (s*t) ∂ρ)).mono_nonneg
    (hf.aemeasurable.mul hmeasure.aemeasurable).aestronglyMeasurable
  · filter_upwards [hf₀] with z hz using mul_nonneg hz (hp z)
  · filter_upwards [hf₀] with z hz using mul_le_mul_of_nonneg_left (hu z) hz

theorem iid_tilt_cutoff_moments {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) (s b : ℝ) :
    let d := n+1
    let P := Measure.pi (fun _ : Fin d => μ)
    let S (y : Fin d → ℝ) := ∑ j, y j
    let A := {y | S y ≤ b}
    let F (z : ℝ) := Real.exp (s*z)
    let G (z : ℝ) := F z*expCutoff (iidSumLaw n μ) s (b-z)
    mgf S (P.restrict A) s = (∫ z, G z ∂μ) ∧
      (∫ y in A, S y*Real.exp (s*S y) ∂P) = (d : ℝ)*(∫ z, z*G z ∂μ) := by
  let d := n+1
  let P := Measure.pi (fun _ : Fin d => μ)
  let S (y : Fin d → ℝ) := ∑ j, y j
  let A := {y | S y ≤ b}
  let F (z : ℝ) := Real.exp (s*z)
  let G (z : ℝ) := F z*expCutoff (iidSumLaw n μ) s (b-z)
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hFi : Integrable F μ := integrable_exp_of_ae_bounded measurable_id.aemeasurable
    (hμ.mono fun z hz => by simpa [abs_of_nonneg hz.1] using hz.2) s
  have hzy : ∀ᵐ z ∂μ, 0 ≤ z*F z := hμ.mono fun z hz => mul_nonneg hz.1 (Real.exp_pos _).le
  have hzF : Integrable (fun z => z*F z) μ := hFi.mono_nonneg
    (measurable_id.mul hF).aestronglyMeasurable hzy
    (hμ.mono fun _ hz => mul_le_of_le_one_left (Real.exp_pos _).le hz.2)
  have hFr : Integrable F (iidSumLaw n μ) := integrable_exp_of_ae_bounded measurable_id.aemeasurable
    ((iidSumLaw_ae_mem μ hμ).mono fun z hz => by simpa [abs_of_nonneg hz.1] using hz.2) s
  have hSF : Integrable (fun y => F (S y)) P := integrable_exp_of_ae_bounded
    (measurable_iidSum d).aemeasurable
    ((iidSum_ae_mem μ hμ).mono fun z hz => by simpa only [abs_of_nonneg hz.1] using hz.2) s
  have hsplit (i : Fin d) (y : Fin d → ℝ) :
      F (S y) = F (y i)*F (∑ j : Fin n, y (i.succAbove j)) := by
    rw [show S y = _ from Fin.sum_univ_succAbove y i]
    simp [F, mul_add, Real.exp_add]
  change mgf S (P.restrict A) s = (∫ z, G z ∂μ) ∧
    (∫ y in A, S y*F (S y) ∂P) = (d : ℝ)*(∫ z, z*G z ∂μ)
  constructor
  · change (∫ y in A, F (S y) ∂P) = _
    simp_rw [hsplit (0 : Fin d)]
    exact integral_split_iid_cutoff μ b (0 : Fin d) F F hFi hF hFr
  · have hweight (y : Fin d → ℝ) : S y*F (S y) = ∑ i, y i*F (S y) :=
      Finset.sum_mul _ _ _
    have hi (i : Fin d) : IntegrableOn (fun y => y i*F (S y)) A P := by
      apply Integrable.integrableOn
      have hcoord := (measurePreserving_eval (fun _ : Fin d => μ) i).quasiMeasurePreserving.ae hμ
      apply hSF.mono_nonneg (((measurable_pi_apply i).mul (hF.comp (measurable_iidSum d))).aestronglyMeasurable)
      · exact hcoord.mono fun _ hz => mul_nonneg hz.1 (Real.exp_pos _).le
      · exact hcoord.mono fun _ hz => mul_le_of_le_one_left (Real.exp_pos _).le hz.2
    have hterm (i : Fin d) : (∫ y in A, y i*F (S y) ∂P) = ∫ z, z*G z ∂μ := by
      simp_rw [hsplit i, ← mul_assoc]
      simpa only [G, expCutoff, mul_assoc] using
        integral_split_iid_cutoff μ b i (fun z => z*F z) F hzF hF hFr
    simp_rw [hweight]
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp [hterm, nsmul_eq_mul]

end Chord
