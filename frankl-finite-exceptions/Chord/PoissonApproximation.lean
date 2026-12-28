module

public import Chord.IntensityApproximation
public import Chord.LaplaceLimit
public import Chord.PoissonBenchmark
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Approximate the Poisson law by finite iid sums of rare jumps. The
closed quota for the limiting law is handled through a positive margin
in the finite quota and continuity of the benchmark in the deficit. -/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace Chord

noncomputable def iidSumLaw (d : ℕ) (ρ : Measure ℝ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin d => ρ)).map (fun ω => ∑ i, ω i)

theorem measurable_iidSum (d : ℕ) : Measurable (fun ω : Fin d → ℝ => ∑ i, ω i) := by
  fun_prop

instance iidSumLaw_isProbability (d : ℕ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (iidSumLaw d ρ) := by
  refine ⟨?_⟩
  rw [iidSumLaw, Measure.map_apply (measurable_iidSum d) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

theorem iidSumLaw_nonneg (d : ℕ) {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ w ∂ρ, 0 ≤ w) : ∀ᵐ x ∂iidSumLaw d ρ, 0 ≤ x := by
  unfold iidSumLaw
  apply (ae_map_iff (p := fun x : ℝ => 0 ≤ x) (measurable_iidSum d).aemeasurable
    (measurableSet_le measurable_const measurable_id)).mpr
  have h (i : Fin d) : ∀ᵐ ω ∂(Measure.pi (fun _ : Fin d => ρ)), 0 ≤ ω i := by
    have he : MeasurePreserving (Function.eval i) (Measure.pi (fun _ : Fin d => ρ)) ρ :=
      measurePreserving_eval (fun _ : Fin d => ρ) i
    exact he.quasiMeasurePreserving.ae hρ
  filter_upwards [ae_all_iff.mpr h] with ω hω
  exact Finset.sum_nonneg fun i _ => hω i

theorem iidSumLaw_laplace (d : ℕ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (t : ℝ) :
    laplace (iidSumLaw d ρ) t = (laplace ρ t) ^ d := by
  unfold laplace iidSumLaw
  rw [integral_map (measurable_iidSum d).aemeasurable (by fun_prop)]
  simp only [Finset.mul_sum, Real.exp_sum]
  simpa only [Fintype.card_fin] using
    (integral_fintype_prod_eq_pow (ι := Fin d) (μ := ρ) (fun x => Real.exp (-t * x)))

/-- The finite bound specialized to the law of an iid sum. -/
def FiniteTailBound : Prop :=
  ∀ (d : ℕ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (c l : ℝ),
    1 ≤ d → 1 ≤ c → 0 < l → (∀ᵐ w ∂ρ, w ∈ Set.Icc (0 : ℝ) 1) →
    (iidSumLaw d ρ).real (Set.Iic ((d : ℝ) * (∫ w, w ∂ρ) / c - l)) ≤ V d c l

theorem finiteTailBound_of_iid
    (h : ∀ {d : ℕ}, 1 ≤ d → ∀ {c l μ : ℝ}, 1 ≤ c → 0 < l →
      ∀ (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] (Y : Fin d → (Fin d → ℝ) → ℝ),
      (∀ i, Measurable (Y i)) → iIndepFun Y P →
      (∀ i j, P.map (Y i) = P.map (Y j)) →
      (∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i, ∫ ω, Y i ω ∂P = μ) →
      P.real {ω | ∑ i, Y i ω ≤ (d : ℝ) * μ / c - l} ≤ V d c l) :
    FiniteTailBound := by
  intro d ρ _ c l hd hc hl hs
  let P := Measure.pi (fun _ : Fin d => ρ)
  have hEval (i : Fin d) : MeasurePreserving (Function.eval i) P ρ :=
    measurePreserving_eval (fun _ : Fin d => ρ) i
  have hIndep : iIndepFun (fun (i : Fin d) (ω : Fin d → ℝ) => ω i) P :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  rw [iidSumLaw, map_measureReal_apply (measurable_iidSum d) measurableSet_Iic]
  exact h hd hc hl P (fun i ω => ω i) (fun i => (hEval i).measurable) hIndep
    (fun i j => (hEval i).map_eq.trans (hEval j).map_eq.symm)
    (fun i => (hEval i).quasiMeasurePreserving.ae hs)
    (fun i => by
      change (∫ ω, Function.eval i ω ∂P) = ∫ w, w ∂ρ
      have hi := integral_map (μ := P) (f := id) (hEval i).measurable.aemeasurable
        aestronglyMeasurable_id
      rw [(hEval i).map_eq] at hi
      exact hi.symm)

namespace PoissonApproximation
open IntensityApproximation

noncomputable def trialLaw (c : ℝ) (ν : Measure ℝ) (n : ℕ) : Measure ℝ :=
  rareJump (complete ν n) (c / (trials c (complete ν n) n : ℝ))

theorem trialLaw_prob {c : ℝ} (hc : 0 ≤ c) {ν : Measure ℝ}
    (hν : Integrable (fun w : ℝ => w) ν) (n : ℕ) :
    IsProbabilityMeasure (trialLaw c ν n) := by
  have := complete_finite hν n
  exact rareJump_probability (div_nonneg hc (Nat.cast_nonneg _)) (trial_mass_le c _ n)

theorem trialLaw_support (c : ℝ) {ν : Measure ℝ}
    (hν : ∀ᵐ w ∂ν, w ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    ∀ᵐ w ∂trialLaw c ν n, w ∈ Set.Icc (0 : ℝ) 1 :=
  rareJump_supported _ (complete_support hν n)

theorem trialLaw_moment {c : ℝ} (hc : 0 ≤ c) {ν : Measure ℝ}
    (hν : Integrable (fun w : ℝ => w) ν) (hs : ∀ᵐ w ∂ν, w ∈ Set.Ioc (0 : ℝ) 1)
    (n : ℕ) :
    (∫ w, w ∂trialLaw c ν n) = (c / (trials c (complete ν n) n : ℝ)) * moment ν := by
  have := complete_finite hν n
  have hI : Integrable (fun w : ℝ => w) (complete ν n) := by
    unfold complete
    exact (hν.mono_measure Measure.restrict_le_self).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  unfold trialLaw
  rw [rareJump_integral (div_nonneg hc (Nat.cast_nonneg _)) (trial_mass_le c _ n) hI]
  change _ * moment (complete ν n) + _ * 0 = _
  rw [complete_moment (hs.mono fun _ h => h.1.le) hν, mul_zero, add_zero]

noncomputable def approx (c : ℝ) (ν : Measure ℝ) (n : ℕ) : Measure ℝ :=
  iidSumLaw (trials c (complete ν n) n) (trialLaw c ν n)

theorem laplace_approx_tendsto {c : ℝ} (hc : 0 ≤ c) {ν : Measure ℝ}
    (hν : Integrable (fun w : ℝ => w) ν) (hs : ∀ᵐ w ∂ν, w ∈ Set.Ioc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => laplace (approx c ν n) t) atTop
      (𝓝 (Real.exp (c * ∫ w, Real.exp (-t * w) - 1 ∂ν))) := by
  let (n : ℕ) := trialLaw_prob hc hν n
  have h (n : ℕ) : laplace (approx c ν n) t =
      (1 + (c * ∫ w, Real.exp (-t * w) - 1 ∂complete ν n) /
        (trials c (complete ν n) n : ℝ)) ^ trials c (complete ν n) n := by
    have := complete_finite hν n
    unfold approx
    rw [iidSumLaw_laplace]
    unfold laplace trialLaw
    rw [rareJump_laplace (div_nonneg hc (Nat.cast_nonneg _)) (trial_mass_le c _ n)
      ((complete_support hs n).mono fun _ h => h.1) ht, div_mul_eq_mul_div]
  simp only [h]
  exact tendsto_one_add_div_pow_exp_varying (tendsto_trials c (complete ν))
    ((tendsto_integral_complete (hs.mono fun _ h => h.1) hν
      (exp_deficit_integrable hν (hs.mono fun _ h => h.1.le) ht)).const_mul c)

/-- The inequality part of (I_P) follows from the inequality part of (I).
The argument neither assumes a finite intensity nor continuity of the
limiting CDF at the threshold. -/
theorem lower_tail_of_finite_bound (hfinite : FiniteTailBound) {c l : ℝ}
    (hc : 1 < c) (hl : 0 < l)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) (hs : ∀ᵐ w ∂ν, w ∈ Set.Ioc (0 : ℝ) 1)
    (hν : Integrable (fun w : ℝ => w) ν)
    (S : Ω → ℝ) (hlaw : PoissonSum P c ν S) :
    P.real {ω | S ω ≤ (∫ w, w ∂ν) - l} ≤ Vinf c l := by
  obtain ⟨hS, hSn, hLp⟩ := hlaw
  let P' := P.map S
  have : IsProbabilityMeasure P' := ⟨by rw [Measure.map_apply hS MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩
  have hP' : ∀ᵐ x ∂P', 0 ≤ x :=
    (ae_map_iff hS.aemeasurable (measurableSet_le measurable_const measurable_id)).mpr hSn
  have hc₀ : 0 < c := by linarith
  let (n : ℕ) := trialLaw_prob hc₀.le hν n
  let (n : ℕ) : IsProbabilityMeasure (approx c ν n) := iidSumLaw_isProbability _ _
  have hApr (n : ℕ) : ∀ᵐ x ∂approx c ν n, 0 ≤ x :=
    iidSumLaw_nonneg _ ((trialLaw_support c hs n).mono fun _ h => h.1)
  have hT (k : ℕ) : Tendsto (fun n => laplace (approx c ν n) k) atTop (𝓝 (laplace P' k)) := by
    have h : laplace P' k = Real.exp (c * ∫ w, Real.exp (-(k : ℝ) * w) - 1 ∂ν) := by
      unfold laplace P'
      rw [integral_map hS.aemeasurable (by fun_prop), hLp _ (Nat.cast_nonneg k)]
    rw [h]
    exact laplace_approx_tendsto hc₀.le hν hs (Nat.cast_nonneg k)
  let b := moment ν - l
  change P.real (S ⁻¹' Set.Iic b) ≤ Vinf c l
  rw [← map_measureReal_apply hS measurableSet_Iic]
  change P'.real (Set.Iic b) ≤ _
  apply le_of_forall_gt_imp_ge_of_dense
  intro a ha
  have hcont := continuousAt_Vinf hc hl
  obtain ⟨l', hl', hlt, hsmall⟩ : ∃ l' : ℝ, 0 < l' ∧ l' < l ∧ Vinf c l' < a := by
    have ht : Tendsto (fun n : ℕ => l - cutoff n) atTop (𝓝 l) := by
      have := IntensityApproximation.tendsto_cutoff
      simpa using (tendsto_const_nhds (x := l)).sub this
    have hEvent := (hcont.tendsto.comp ht).eventually (Iio_mem_nhds ha)
    obtain ⟨n, hn, hh⟩ := ((ht.eventually (Ioi_mem_nhds hl)).and hEvent).exists
    exact ⟨l - cutoff n, hn, sub_lt_self _ (by unfold cutoff; positivity), hh⟩
  refine (lowerTail_le_of_laplace_tendsto hP' hApr hT (show b < moment ν - l' by
    dsimp [b]; linarith) (u := fun n => V (trials c (complete ν n) n) c l')
    ((tendsto_V_atTop hc hl').comp (tendsto_trials c (complete ν))) ?_).trans hsmall.le
  apply Eventually.of_forall
  intro n
  let d := trials c (complete ν n) n
  let ρ := trialLaw c ν n
  have hmean := trialLaw_moment hc₀.le hν hs n
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (trials_pos c (complete ν n) n).ne'
  have hb' : (d : ℝ) * (∫ w, w ∂ρ) / c - l' = moment ν - l' := by
    rw [show (∫ w, w ∂ρ) = (c / (d : ℝ)) * moment ν from hmean]
    field_simp
  have hh := hfinite d ρ c l' (trials_pos c (complete ν n) n) hc.le hl' (trialLaw_support c hs n)
  rw [hb'] at hh
  exact hh

end PoissonApproximation
end Chord
