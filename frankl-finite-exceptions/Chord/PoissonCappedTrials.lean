module

public import Chord.PoissonExponentDerivative
public import Chord.PoissonLawExistence

@[expose] public section

/-! Capping each iid piece of a Poisson sum preserves the direction of
the lower-tail comparison at the very same closed cutoff. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Chord
open IntensityApproximation

private theorem capped_trial_cutoff {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (d : ℕ) (b : ℝ) :
    (iidSumLaw d Q).real (Iic b) ≤
      (iidSumLaw d (Q.map (fun y : ℝ => min y 1))).real (Iic b) := by
  let f (y : ℝ) := min y 1
  have hf : Measurable f := measurable_id.min measurable_const
  let : IsProbabilityMeasure (Q.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hg : Measurable (fun (y : Fin d → ℝ) i => f (y i)) :=
    Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)
  change _ ≤ (iidSumLaw d (Q.map f)).real _
  unfold iidSumLaw
  rw [← Measure.pi_map_pi (fun _ : Fin d => hf.aemeasurable),
    Measure.map_map (measurable_iidSum d) hg,
    map_measureReal_apply ((measurable_iidSum d).comp hg) measurableSet_Iic,
    map_measureReal_apply (measurable_iidSum d) measurableSet_Iic]
  exact measureReal_mono (fun y hy => (Finset.sum_le_sum fun i _ => min_le_left (y i) 1).trans hy)

private theorem poisson_iid_pieces {P Q ν : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : PoissonSum P 1 ν id) (d : ℕ) (hd : 0 < d)
    (hQ : PoissonSum Q ((d : ℝ)⁻¹) ν id) : P = iidSumLaw d Q := by
  apply ext_of_laplace_eq hP.2.1 (iidSumLaw_nonneg d hQ.2.1)
  intro t
  rw [iidSumLaw_laplace]
  change (∫ x, Real.exp (-(t : ℝ)*id x) ∂P) = (∫ x, Real.exp (-(t : ℝ)*id x) ∂Q)^d
  rw [hP.2.2 _ (Nat.cast_nonneg _),hQ.2.2 _ (Nat.cast_nonneg _),← Real.exp_nat_mul]
  congr 1
  have hdn : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [← mul_assoc,mul_inv_cancel₀ hdn]

private theorem capped_trial_le (ε t y : ℝ) (hε : 0 ≤ ε) (ht : 0 ≤ t) (hy : 0 ≤ y) :
    (1-ε)*y - Real.exp (-t*(1+ε))*(y*Real.exp (t*y)) ≤ min y 1 := by
  have h0 := mul_nonneg (Real.exp_pos (-t*(1+ε))).le (mul_nonneg hy (Real.exp_pos (t*y)).le)
  apply le_min
  · nlinarith only [mul_nonneg hε hy,h0]
  · by_cases he : y ≤ 1+ε
    · by_cases h1 : y ≤ 1
      · nlinarith only [mul_nonneg hε hy,h0,h1]
      · nlinarith only [mul_nonneg hε (sub_nonneg.mpr (le_of_not_ge h1)),he,h0]
    · have h : y ≤ Real.exp (-t*(1+ε))*(y*Real.exp (t*y)) := by
        rw [← mul_left_comm y, ← Real.exp_add]
        exact le_mul_of_one_le_right hy (Real.one_le_exp_iff.mpr
          (by nlinarith only [mul_nonneg ht (sub_nonneg.mpr (le_of_not_ge he))]))
      nlinarith only [mul_nonneg hε hy,h]

private theorem poisson_capped_mean_tendsto
    {ν : Measure ℝ} (hν : Integrable (fun w : ℝ => w) ν)
    (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) (Q : ℕ → Measure ℝ)
    [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, PoissonSum (Q n) (((n : ℝ)+1)⁻¹) ν id) :
    Tendsto (fun n : ℕ => ((n : ℝ)+1)*(∫ y, min y 1 ∂Q n)) atTop (𝓝 (moment ν)) := by
  let x := moment ν
  let a (n : ℕ) : ℝ := (n : ℝ)+1
  let m (n : ℕ) := a n*(∫ y, min y 1 ∂Q n)
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have haT : Tendsto a atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hx : 0 ≤ x := integral_nonneg_of_ae (hs.mono fun _ hw => hw.1.le)
  have hY (n : ℕ) (t : ℝ) : Integrable (fun y : ℝ => Real.exp (t*y)) (Q n) :=
    (poissonSum_exponential (inv_nonneg.mpr (ha n).le) hν hs (hQ n) t).1
  have hY' (n : ℕ) (t : ℝ) : Integrable (fun y : ℝ => y*Real.exp (t*y)) (Q n) := by
    refine ((hY n (t+1)).mono_nonneg (by fun_prop)
      ((hQ n).2.1.mono fun y hy => mul_nonneg hy (Real.exp_pos _).le)) ?_
    filter_upwards [(hQ n).2.1] with y hy
    change 0 ≤ y at hy
    rw [add_mul,one_mul,Real.exp_add,mul_comm (Real.exp (t*y))]
    exact mul_le_mul_of_nonneg_right (show y ≤ Real.exp y by linarith only [Real.add_one_le_exp y]) (Real.exp_pos _).le
  have hcap (n : ℕ) : Integrable (fun y : ℝ => min y 1) (Q n) := by
    exact (integrable_const (1 : ℝ)).mono_nonneg (by fun_prop)
      ((hQ n).2.1.mono fun y hy => le_min hy zero_le_one)
      (ae_of_all _ fun _ => min_le_right _ _)
  have hmean (n : ℕ) : (∫ y, y ∂Q n) = (a n)⁻¹*x :=
    poissonSum_mean (inv_nonneg.mpr (ha n).le) hν hs (hQ n)
  have hYid (n : ℕ) : Integrable (fun y : ℝ => y) (Q n) := by simpa using hY' n 0
  have hm (n : ℕ) : m n ≤ x := by
    dsimp only [m]
    calc
      a n*(∫ y, min y 1 ∂Q n) ≤ a n*(∫ y, y ∂Q n) :=
        mul_le_mul_of_nonneg_left (integral_mono (hcap n) (hYid n) (fun y => min_le_left _ _)) (ha n).le
      _ = x := by rw [hmean,← mul_assoc,mul_inv_cancel₀ (ha n).ne',one_mul]
  have hlower (ε t : ℝ) (hε : 0 ≤ ε) (ht : 0 ≤ t) (n : ℕ) :
      (1-ε)*x - Real.exp (-t*(1+ε))*(∫ w, w*Real.exp (t*w) ∂ν)*
        Real.exp ((a n)⁻¹*∫ w, Real.exp (t*w)-1 ∂ν) ≤ m n := by
    have h := integral_mono_ae
      (((hYid n).const_mul (1-ε)).sub ((hY' n t).const_mul (Real.exp (-t*(1+ε)))))
      (hcap n) ((hQ n).2.1.mono fun y hy => capped_trial_le ε t y hε ht hy)
    change (∫ y, (1-ε)*y - Real.exp (-t*(1+ε))*(y*Real.exp (t*y)) ∂Q n) ≤ _ at h
    rw [integral_sub ((hYid n).const_mul _) ((hY' n t).const_mul _),integral_const_mul,
      integral_const_mul,hmean,poissonSum_exponential_weighted (inv_nonneg.mpr (ha n).le) hν hs (hQ n),
      (poissonSum_exponential (inv_nonneg.mpr (ha n).le) hν hs (hQ n) t).2] at h
    have he : a n*(a n)⁻¹ = 1 := mul_inv_cancel₀ (ha n).ne'
    calc
      _ = a n*((1-ε)*((a n)⁻¹*x) -
          Real.exp (-t*(1+ε))*(((a n)⁻¹*(∫ w, w*Real.exp (t*w) ∂ν))*
          Real.exp ((a n)⁻¹*∫ w, Real.exp (t*w)-1 ∂ν))) := by
            conv_rhs => rw [show a n*(_ - _) = (a n*(a n)⁻¹)*
                ((1-ε)*x - Real.exp (-t*(1+ε))*(∫ w, w*Real.exp (t*w) ∂ν)*
                  Real.exp ((a n)⁻¹*∫ w, Real.exp (t*w)-1 ∂ν)) by ring]
            rw [he,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (ha n).le
  change Tendsto m atTop (𝓝 x)
  apply tendsto_order.mpr
  refine ⟨fun r hr => ?_,fun r hr => Eventually.of_forall fun n => (hm n).trans_lt hr⟩
  obtain ⟨ε,hε,hεr⟩ : ∃ ε : ℝ, 0 < ε ∧ r < (1-ε)*x := by
    refine ⟨(x-r)/(2*(x+1)),by positivity,?_⟩
    have he : 0 < 2*(x+1) := by positivity
    rw [show (1-(x-r)/(2*(x+1)))*x = x-((x-r)*x)/(2*(x+1)) by ring]
    rw [lt_sub_iff_add_lt,← lt_sub_iff_add_lt',div_lt_iff₀ he]
    nlinarith only [mul_pos (sub_pos.mpr hr) (show 0 < x+2 by positivity)]
  have htL : Tendsto (fun t : ℝ => Real.exp (-t*ε)*x) atTop (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t*ε) atTop atTop :=
      (tendsto_mul_const_atTop_of_pos hε).mpr tendsto_id
    have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
    simpa only [Function.comp_def,neg_mul,zero_mul] using he.mul_const x
  obtain ⟨t,ht,htsmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (htL.eventually (Iio_mem_nhds (sub_pos.mpr hεr)))).exists
  have hInt : Integrable (fun w : ℝ => w*Real.exp (t*w)) ν := by
    apply (hν.const_mul (Real.exp t)).mono_nonneg (by fun_prop)
    · exact hs.mono fun w hw => mul_nonneg hw.1.le (Real.exp_pos _).le
    · exact hs.mono fun w hw => by
        rw [mul_comm (Real.exp t)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by simpa using mul_le_mul_of_nonneg_left hw.2 ht)) hw.1.le
  have hc : Real.exp (-t*(1+ε))*(∫ w, w*Real.exp (t*w) ∂ν) ≤ Real.exp (-t*ε)*x := by
    calc
      _ ≤ Real.exp (-t*(1+ε))*(∫ w, Real.exp t*w ∂ν) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact integral_mono_ae hInt (hν.const_mul _) (hs.mono fun w hw => by
          rw [mul_comm (Real.exp t)]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (by simpa using mul_le_mul_of_nonneg_left hw.2 ht)) hw.1.le)
      _ = _ := by rw [integral_const_mul,← mul_assoc,← Real.exp_add]; congr 2; ring
  let K := Real.exp (-t*(1+ε))*(∫ w, w*Real.exp (t*w) ∂ν)
  have hlim : Tendsto (fun n => (1-ε)*x -
      K*Real.exp ((a n)⁻¹*∫ w, Real.exp (t*w)-1 ∂ν)) atTop (𝓝 ((1-ε)*x-K)) := by
    have h := Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_inv_atTop_zero.comp haT).mul_const (∫ w, Real.exp (t*w)-1 ∂ν))
    simpa using (tendsto_const_nhds (x := (1-ε)*x)).sub (h.const_mul K)
  filter_upwards [hlim.eventually (Ioi_mem_nhds (show r < (1-ε)*x-K by
    have h : Real.exp (-t*ε)*x < (1-ε)*x-r := htsmall
    dsimp only [K]
    linarith only [hc,h]))] with n hn
  exact (show r < _ from hn).trans_le (hlower ε t hε.le ht n)

theorem exists_capped_poisson_trials {P ν : Measure ℝ} [IsProbabilityMeasure P]
    (hν : Integrable (fun w : ℝ => w) ν) (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1)
    (hP : PoissonSum P 1 ν id) :
    ∃ ρ : ℕ → Measure ℝ, (∀ n, IsProbabilityMeasure (ρ n)) ∧
      (∀ n, ∀ᵐ w ∂ρ n, w ∈ Icc (0 : ℝ) 1) ∧
      (∀ n b, P.real (Iic b) ≤ (iidSumLaw (n+1) (ρ n)).real (Iic b)) ∧
      Tendsto (fun n : ℕ => ((n : ℝ)+1)*(∫ w, w ∂ρ n)) atTop (𝓝 (moment ν)) := by
  have h (n : ℕ) : ∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧
      PoissonSum Q (((n : ℝ)+1)⁻¹) ν id :=
    exists_PoissonSum_law (by positivity) hν hs
  choose Q hQp hQ using h
  let (n : ℕ) := hQp n
  let ρ (n : ℕ) := (Q n).map (fun y : ℝ => min y 1)
  have hf : Measurable (fun y : ℝ => min y 1) := measurable_id.min measurable_const
  have hρp (n : ℕ) : IsProbabilityMeasure (ρ n) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  refine ⟨ρ,hρp,?_,?_,?_⟩
  · intro n
    exact (ae_map_iff hf.aemeasurable measurableSet_Icc).mpr
      ((hQ n).2.1.mono fun y hy => ⟨le_min hy zero_le_one,min_le_right _ _⟩)
  · intro n b
    have he := poisson_iid_pieces hP (n+1) (Nat.succ_pos n)
      (by simpa only [Nat.cast_add,Nat.cast_one] using hQ n)
    rw [he]
    exact capped_trial_cutoff (n+1) b
  · have he (n : ℕ) : (∫ w, w ∂ρ n) = ∫ y, min y 1 ∂Q n :=
      integral_map hf.aemeasurable aestronglyMeasurable_id
    simpa only [he] using poisson_capped_mean_tendsto hν hs Q hQ

end Chord
