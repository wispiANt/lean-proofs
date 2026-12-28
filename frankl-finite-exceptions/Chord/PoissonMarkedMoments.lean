module

public import Chord.PoissonMarkCount

@[expose] public section

/-! The first moments of the marked Poisson joint law on the finite
count cutoff. -/

open MeasureTheory Set
open ProbabilityTheory (poissonMeasure)
open scoped MeasureTheory NNReal ENNReal

namespace Chord

open IntensityApproximation

theorem iidSumLaw_integrable_moment (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun w : ℝ => w) μ) :
    Integrable (fun w : ℝ => w) (iidSumLaw n μ) ∧ moment (iidSumLaw n μ) = (n : ℝ)*moment μ := by
  have hEval (i : Fin n) : MeasurePreserving (Function.eval i) (Measure.pi (fun _ : Fin n => μ)) μ :=
    measurePreserving_eval _ _
  have hI (i : Fin n) : Integrable (fun y : Fin n → ℝ => y i) (Measure.pi (fun _ : Fin n => μ)) :=
    (hEval i).integrable_comp_of_integrable hμ
  have hM (i : Fin n) : (∫ y : Fin n → ℝ, y i ∂(Measure.pi (fun _ : Fin n => μ))) = moment μ := by
    have h := integral_map (hEval i).measurable.aemeasurable (f := id) (μ := Measure.pi (fun _ : Fin n => μ)) aestronglyMeasurable_id
    rw [(hEval i).map_eq] at h
    exact h.symm
  constructor
  · unfold iidSumLaw
    change Integrable id _
    apply (integrable_map_measure (f := fun y : Fin n → ℝ => ∑ i, y i)
      aestronglyMeasurable_id (measurable_iidSum n).aemeasurable).mpr
    change Integrable (fun y : Fin n → ℝ => ∑ i, y i) (Measure.pi (fun _ : Fin n => μ))
    exact integrable_finsetSum (f := fun (i : Fin n) (y : Fin n → ℝ) => y i) Finset.univ (fun i _ => hI i)
  · unfold moment iidSumLaw
    change (∫ y, id y ∂Measure.map _ _) = _
    rw [integral_map (measurable_iidSum n).aemeasurable aestronglyMeasurable_id]
    change (∫ y : Fin n → ℝ, ∑ i, y i ∂Measure.pi (fun _ : Fin n => μ)) = (n : ℝ)*moment μ
    rw [integral_finsetSum (f := fun (i : Fin n) (y : Fin n → ℝ) => y i)
      Finset.univ (fun i _ => hI i)]
    simp only [hM,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem conv_integrable_additive_moment (Q M : Measure ℝ) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure M] (hQ : Integrable (fun w : ℝ => w) Q)
    (hM : Integrable (fun w : ℝ => w) M) :
    Integrable (fun w : ℝ => w) (Q ∗ M) ∧ moment (Q ∗ M) = moment Q+moment M := by
  have hQ' : Integrable (fun p : ℝ × ℝ => p.1) (Q.prod M) := hQ.comp_fst M
  have hM' : Integrable (fun p : ℝ × ℝ => p.2) (Q.prod M) := hM.comp_snd Q
  have hF : Measurable (fun p : ℝ × ℝ => p.1+p.2) := by fun_prop
  constructor
  · unfold Measure.conv
    change Integrable id _
    exact (integrable_map_measure (f := fun p : ℝ × ℝ => p.1+p.2)
      aestronglyMeasurable_id hF.aemeasurable).mpr (hQ'.add hM')
  · unfold moment Measure.conv
    change (∫ y, id y ∂Measure.map _ _) = _
    rw [integral_map hF.aemeasurable aestronglyMeasurable_id]
    change (∫ p : ℝ × ℝ, p.1+p.2 ∂Q.prod M) = _
    rw [integral_add hQ' hM']
    change (∫ p, id p.1 ∂Q.prod M)+(∫ p, id p.2 ∂Q.prod M) = _
    rw [integral_fun_fst id,integral_fun_snd id]
    simp

theorem poissonMarkJoint_apply_count_cutoff_integral (Q μ : Measure ℝ)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure μ] (r : ℝ≥0) (k : ℕ)
    {g : ℕ × ℝ → ℝ} (hg : Integrable g (poissonMarkJoint Q μ r)) :
    (∫ z in {z : ℕ × ℝ | z.1 ≤ k}, g z ∂poissonMarkJoint Q μ r) =
      ∑ n ∈ Finset.range (k+1), (poissonMeasure r).real {n}*
        (∫ y, g (n,y) ∂(Q ∗ iidSumLaw n μ)) := by
  let A : Set (ℕ × ℝ) := {z | z.1 ≤ k}
  let J (n : ℕ) := (Q ∗ iidSumLaw n μ).map (fun y => (n,y))
  let W (n : ℕ) := poissonMeasure r {n} • J n
  have hA : MeasurableSet A := (Measurable.of_discrete : Measurable (fun n : ℕ => n)).comp measurable_fst
    |> fun h => measurableSet_le h measurable_const
  have hI := hg.indicator hA
  change Integrable (A.indicator g) (Measure.sum W) at hI
  rw [← integral_indicator hA]
  change (∫ z, A.indicator g z ∂Measure.sum W) = _
  rw [integral_sum_measure hI]
  rw [tsum_eq_sum (s := Finset.range (k+1)) (by
    intro n hn
    have hnk : ¬ n ≤ k := fun h => hn (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    have hC : ∀ᵐ z ∂J n, z ∉ A :=
      (ae_map_iff (by fun_prop : Measurable (fun y : ℝ => (n,y))).aemeasurable hA.compl).mpr
        (ae_of_all _ fun y h => hnk h)
    have hZ : (A.indicator g) =ᵐ[W n] 0 := Measure.ae_smul_measure
      (hC.mono fun z hz => indicator_of_notMem hz _) _
    rw [integral_congr_ae hZ]
    exact integral_zero _ _)]
  apply Finset.sum_congr rfl
  intro n hn
  have hnk : n ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  by_cases h0 : poissonMeasure r {n} = 0
  · simp [W,h0,measureReal_def]
  · have hI' : Integrable (A.indicator g) (W n) := hI.mono_measure (Measure.le_sum _ n)
    have hI'' : Integrable (A.indicator g) (J n) :=
      (integrable_smul_measure h0 (measure_ne_top _ _)).mp hI'
    have hmap : Measurable (fun y : ℝ => (n,y)) := by fun_prop
    rw [show W n = poissonMeasure r {n} • J n from rfl,integral_smul_measure,smul_eq_mul]
    rw [show J n = (Q ∗ iidSumLaw n μ).map (fun y => (n,y)) from rfl]
    rw [integral_map hmap.aemeasurable hI''.aestronglyMeasurable]
    simp [A,hnk,measureReal_def]

end Chord
