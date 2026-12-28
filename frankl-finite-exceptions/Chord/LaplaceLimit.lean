module

public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.CDF
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Convergence at natural-number arguments of a nonnegative law's
Laplace transform controls integrals of continuous functions of
`exp (-x)`. The lower-tail transfer allows a positive margin at the
approximating quotas, so it works even at atoms of the limiting law. -/

open Filter MeasureTheory
open scoped Topology

namespace Chord

noncomputable def laplace (P : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ x, Real.exp (-t * x) ∂P

private theorem exp_neg_mem_unit {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩

private theorem exp_neg_integrable {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, 0 ≤ x) (k : ℕ) :
    Integrable (fun x => Real.exp (-(k : ℝ) * x)) P := by
  apply (integrable_const (1 : ℝ)).mono_nonneg (by fun_prop)
  · exact ae_of_all _ fun _ => (Real.exp_pos _).le
  · filter_upwards [hP] with x hx
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hx)

private theorem integral_polynomial_exp_neg {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, 0 ≤ x) (p : Polynomial ℝ) :
    (∫ x, p.eval (Real.exp (-x)) ∂P) =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * laplace P k := by
  have he (x : ℝ) (k : ℕ) : Real.exp (-x) ^ k = Real.exp (-(k : ℝ) * x) := by
    rw [← Real.exp_nat_mul, mul_neg, neg_mul]
  simp only [Polynomial.eval_eq_sum_range, he]
  rw [integral_finsetSum _ (fun k _ => (exp_neg_integrable hP k).const_mul (p.coeff k))]
  simp only [integral_const_mul, laplace]

private theorem integral_exp_neg_approx {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, 0 ≤ x) {f : ℝ → ℝ} (hf : Continuous f)
    (hbound : ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖f x‖ ≤ C)
    {p : Polynomial ℝ} {e : ℝ}
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, |p.eval x - f x| < e) :
    dist (∫ x, p.eval (Real.exp (-x)) ∂P) (∫ x, f (Real.exp (-x)) ∂P) ≤ e := by
  obtain ⟨C, hC⟩ := hbound
  have hfmeas : Continuous (fun x : ℝ => f (Real.exp (-x))) := by fun_prop
  have hpmeas : Continuous (fun x : ℝ => p.eval (Real.exp (-x))) := by fun_prop
  have hfi : Integrable (fun x => f (Real.exp (-x))) P :=
    (integrable_const C).mono hfmeas.aestronglyMeasurable <| by
      filter_upwards [hP] with x hx
      exact (hC _ (exp_neg_mem_unit hx)).trans (Real.le_norm_self _)
  have hsmall : ∀ᵐ x ∂P, ‖p.eval (Real.exp (-x)) - f (Real.exp (-x))‖ ≤ e := by
    filter_upwards [hP] with x hx
    exact (h _ (exp_neg_mem_unit hx)).le
  have hdiff : Integrable (fun x => p.eval (Real.exp (-x)) - f (Real.exp (-x))) P :=
    (integrable_const e).mono (hpmeas.sub hfmeas).aestronglyMeasurable
      (hsmall.mono fun _ hle => hle.trans (Real.le_norm_self _))
  have hpi : Integrable (fun x => p.eval (Real.exp (-x))) P := by
    have hi := hdiff.add hfi
    have hEq : (fun x => p.eval (Real.exp (-x)) - f (Real.exp (-x))) +
        (fun x => f (Real.exp (-x))) = (fun x => p.eval (Real.exp (-x))) := by
      funext x
      exact sub_add_cancel _ _
    rw [hEq] at hi
    exact hi
  rw [dist_eq_norm, ← integral_sub hpi hfi]
  simpa [probReal_univ] using norm_integral_le_of_norm_le_const hsmall

theorem tendsto_integral_of_laplace_tendsto
    {ι : Type*} {F : Filter ι} {P : Measure ℝ} [IsProbabilityMeasure P] {Ps : ι → Measure ℝ}
    [∀ n, IsProbabilityMeasure (Ps n)]
    (hP : ∀ᵐ x ∂P, 0 ≤ x) (hPs : ∀ n, ∀ᵐ x ∂(Ps n), 0 ≤ x)
    (hLaplace : ∀ k : ℕ, Tendsto (fun n => laplace (Ps n) k) F (𝓝 (laplace P k)))
    {f : ℝ → ℝ} (hf : Continuous f)
    (hbound : ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖f x‖ ≤ C) :
    Tendsto (fun n => ∫ x, f (Real.exp (-x)) ∂(Ps n)) F
      (𝓝 (∫ x, f (Real.exp (-x)) ∂P)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn
    (ε / 3) (by linarith)
  have hpT : Tendsto (fun n => ∫ x, p.eval (Real.exp (-x)) ∂(Ps n)) F
      (𝓝 (∫ x, p.eval (Real.exp (-x)) ∂P)) := by
    simp only [integral_polynomial_exp_neg hP, integral_polynomial_exp_neg (hPs _)]
    exact tendsto_finsetSum _ fun k _ => (hLaplace k).const_mul (p.coeff k)
  filter_upwards [Metric.tendsto_nhds.mp hpT (ε / 3) (by linarith)] with n hn
  have ha := integral_exp_neg_approx hP hf hbound hp
  have hb := integral_exp_neg_approx (hPs n) hf hbound hp
  rw [dist_comm] at hb
  exact (dist_triangle4 _ _ _ _).trans_lt (by linarith)

private theorem exists_quota_ramp {b B : ℝ} (hb : b < B) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ y, ‖f y‖ ≤ 1) ∧
      ∀ (P : Measure ℝ) [IsProbabilityMeasure P],
        P.real (Set.Iic b) ≤ (∫ x, f (Real.exp (-x)) ∂P) ∧
        (∫ x, f (Real.exp (-x)) ∂P) ≤ P.real (Set.Iic B) := by
  let lo := Real.exp (-B)
  let hi := Real.exp (-b)
  have hgap : 0 < hi - lo := sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hb))
  let f (y : ℝ) : ℝ := max 0 (min 1 ((y - lo) / (hi - lo)))
  have hf : Continuous f := by fun_prop
  have hfLo (y : ℝ) : 0 ≤ f y := le_max_left _ _
  have hfHi (y : ℝ) : f y ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have htop {x : ℝ} (hx : x ≤ b) : f (Real.exp (-x)) = 1 := by
    have hx' : hi ≤ Real.exp (-x) := Real.exp_le_exp.mpr (neg_le_neg hx)
    have hq : 1 ≤ (Real.exp (-x) - lo) / (hi - lo) :=
      (one_le_div hgap).mpr (sub_le_sub_right hx' lo)
    simp only [f, min_eq_left hq, max_eq_right (show (0 : ℝ) ≤ 1 by norm_num)]
  have hbottom {x : ℝ} (hx : B < x) : f (Real.exp (-x)) = 0 := by
    have hx' : Real.exp (-x) ≤ lo := Real.exp_le_exp.mpr (neg_le_neg hx.le)
    have hq : (Real.exp (-x) - lo) / (hi - lo) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx') hgap.le
    simp only [f, max_eq_left ((min_le_right _ _).trans hq)]
  have hint (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      Integrable (fun x => f (Real.exp (-x))) ρ := by
    apply (integrable_const (1 : ℝ)).mono_nonneg (by fun_prop)
    · exact ae_of_all _ fun x => hfLo _
    · exact ae_of_all _ fun x => hfHi _
  have hle (P : Measure ℝ) [IsProbabilityMeasure P] : P.real (Set.Iic b) ≤ ∫ x, f (Real.exp (-x)) ∂P := by
    rw [← integral_indicator_one measurableSet_Iic]
    apply integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Iic) (hint P)
    intro x
    by_cases hx : x ∈ Set.Iic b
    · simp only [Set.indicator_of_mem hx, htop hx, le_rfl]
    · simp only [Set.indicator_of_notMem hx, hfLo]
  have hup (P : Measure ℝ) [IsProbabilityMeasure P] :
      (∫ x, f (Real.exp (-x)) ∂P) ≤ P.real (Set.Iic B) := by
    rw [← integral_indicator_one measurableSet_Iic]
    apply integral_mono (hint P) ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
    intro x
    by_cases hx : x ∈ Set.Iic B
    · simp only [Set.indicator_of_mem hx, hfHi]
    · simp only [Set.indicator_of_notMem hx, hbottom (lt_of_not_ge hx), le_rfl]
  exact ⟨f, hf, fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hfLo y)]; exact hfHi y,
    fun P _ => ⟨hle P, hup P⟩⟩

theorem lowerTail_le_of_laplace_tendsto
    {ι : Type*} {F : Filter ι} [F.NeBot]
    {P : Measure ℝ} [IsProbabilityMeasure P] {Ps : ι → Measure ℝ}
    [∀ n, IsProbabilityMeasure (Ps n)]
    (hP : ∀ᵐ x ∂P, 0 ≤ x) (hPs : ∀ n, ∀ᵐ x ∂(Ps n), 0 ≤ x)
    (hLaplace : ∀ k : ℕ, Tendsto (fun n => laplace (Ps n) k) F (𝓝 (laplace P k)))
    {b B upper : ℝ} (hb : b < B) {u : ι → ℝ} (hu : Tendsto u F (𝓝 upper))
    (hineq : ∀ᶠ n in F, (Ps n).real (Set.Iic B) ≤ u n) :
    P.real (Set.Iic b) ≤ upper := by
  obtain ⟨f, hf, hbounded, hr⟩ := exists_quota_ramp hb
  refine (hr P).1.trans (le_of_tendsto_of_tendsto
    (tendsto_integral_of_laplace_tendsto hP hPs hLaplace hf ⟨1, fun y _ => hbounded y⟩) hu ?_)
  exact hineq.mono fun n hn => ((hr (Ps n)).2).trans hn

theorem eventually_lowerTail_lt_of_laplace_tendsto
    {ι : Type*} {F : Filter ι}
    {P : Measure ℝ} [IsProbabilityMeasure P] {Ps : ι → Measure ℝ}
    [∀ n, IsProbabilityMeasure (Ps n)]
    (hP : ∀ᵐ x ∂P, 0 ≤ x) (hPs : ∀ n, ∀ᵐ x ∂(Ps n), 0 ≤ x)
    (hLaplace : ∀ k : ℕ, Tendsto (fun n => laplace (Ps n) k) F (𝓝 (laplace P k)))
    {b v : ℝ} (hv : P.real (Set.Iic b) < v) :
    ∀ᶠ n in F, (Ps n).real (Set.Iic b) < v := by
  have hv' : ProbabilityTheory.cdf P b < v := by rwa [ProbabilityTheory.cdf_eq_real]
  have ht := ((ProbabilityTheory.cdf P).right_continuous b).mono Set.Ioi_subset_Ici_self
  have hbEvent : ∀ᶠ x : ℝ in 𝓝[>] b, b < x := self_mem_nhdsWithin
  obtain ⟨B, hB, hV⟩ := (hbEvent.and (ht.eventually (Iio_mem_nhds hv'))).exists
  obtain ⟨f, hf, hbounded, hr⟩ := exists_quota_ramp (show b < B from hB)
  have hlim := tendsto_integral_of_laplace_tendsto hP hPs hLaplace hf ⟨1, fun y _ => hbounded y⟩
  have hLt := (hr P).2.trans_lt (by rwa [ProbabilityTheory.cdf_eq_real] at hV)
  exact (hlim.eventually (Iio_mem_nhds hLt)).mono fun n hn => (hr (Ps n)).1.trans_lt hn

theorem ext_of_laplace_eq
    {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ∀ᵐ x ∂P, 0 ≤ x) (hQ : ∀ᵐ x ∂Q, 0 ≤ x)
    (h : ∀ k : ℕ, laplace P k = laplace Q k) :
    P = Q := by
  have cmp {A B : Measure ℝ} [IsProbabilityMeasure A] [IsProbabilityMeasure B]
      (hA : ∀ᵐ x ∂A, 0 ≤ x) (hB : ∀ᵐ x ∂B, 0 ≤ x)
      (he : ∀ k : ℕ, laplace A k = laplace B k) (b : ℝ) :
      ProbabilityTheory.cdf A b ≤ ProbabilityTheory.cdf B b := by
    apply ge_of_tendsto ((ProbabilityTheory.cdf B).right_continuous b |>.mono Set.Ioi_subset_Ici_self)
    filter_upwards [self_mem_nhdsWithin] with B' hB'
    rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real]
    exact lowerTail_le_of_laplace_tendsto (F := (atTop : Filter ℕ)) (Ps := fun _ => B) hA (fun _ => hB)
      (fun k => by rw [he]; exact tendsto_const_nhds)
      hB' tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl)
  apply Measure.ext_of_Iic
  intro b
  rw [← ProbabilityTheory.ofReal_cdf P, ← ProbabilityTheory.ofReal_cdf Q]
  exact congrArg ENNReal.ofReal
    (le_antisymm (cmp hP hQ h b) (cmp hQ hP (fun k => (h k).symm) b))

end Chord
