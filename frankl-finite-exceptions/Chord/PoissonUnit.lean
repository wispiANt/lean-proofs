module

public import Chord.PoissonBenchmark
public import Chord.LaplaceLimit
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The Poisson benchmark and its equality conditions on the unit-jump
branch of the intensity laws. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory NNReal ENNReal

namespace Chord

theorem poisCDF_hasDerivAt (k : ℕ) (z : ℝ) :
    HasDerivAt (poisCDF k) (-(Real.exp (-z) * z^k / k.factorial)) z := by
  have hE : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-z)) z := by
    simpa [Pi.neg_apply] using (hasDerivAt_id z).neg.exp
  have hS : HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range (k+1), x^j / (j.factorial : ℝ))
      (∑ j ∈ Finset.range k, z^j / (j.factorial : ℝ)) z := by
    have hf := HasDerivAt.fun_sum (u := Finset.range (k+1)) (fun j _ =>
      ((hasDerivAt_id z).pow j).div_const (j.factorial : ℝ))
    convert hf using 1
    · funext y
      simp only [Pi.pow_apply, id_eq]
    · rw [Finset.sum_range_succ']
      simp only [id_eq, Nat.cast_zero, zero_mul, zero_div, add_zero,
        Nat.add_sub_cancel, Nat.factorial_succ]
      apply Finset.sum_congr rfl
      intro j _
      field_simp
      push_cast
      ring
  convert hE.mul hS using 1
  · rfl
  · rw [Finset.sum_range_succ]
    ring

theorem poisCDF_strictAntiOn (k : ℕ) : StrictAntiOn (poisCDF k) (Set.Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0)
  · exact fun z _ => (poisCDF_hasDerivAt k z).continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Ici] at hz
    rw [(poisCDF_hasDerivAt k z).deriv]
    exact neg_lt_zero.mpr (div_pos (mul_pos (Real.exp_pos _) (pow_pos hz _)) (by positivity))

private theorem poisson_laplace (r : ℝ≥0) (t : ℝ) :
    laplace Po(ℝ,r) t = Real.exp (r * (Real.exp (-t) - 1)) := by
  rw [laplace, integral_map (μ := Po(r)) Measurable.of_discrete.aemeasurable
    (by fun_prop), integral_poissonMeasure]
  have heq (n : ℕ) : (Real.exp (-r) * (r : ℝ)^n / n.factorial) • Real.exp (-t * n) =
      Real.exp (-r) * (((r : ℝ) * Real.exp (-t))^n / n.factorial) := by
    simp only [smul_eq_mul, mul_pow, ← Real.exp_nat_mul]
    rw [show -t * (n : ℝ) = (n : ℝ) * -t by ring]
    ring
  simp_rw [heq]
  rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * Real.exp (-t))).tsum_eq,
    ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
  congr 1
  ring

theorem poissonSum_map_eq_poissonMeasure_of_unit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {c : ℝ} (hc : 0 ≤ c)
    (ν : Measure ℝ) (hs : ∀ᵐ w ∂ν, w = 1) (S : Ω → ℝ)
    (hlaw : PoissonSum P c ν S) :
    P.map S = Po(ℝ, ENNReal.toNNReal (ENNReal.ofReal (c * ∫ w, w ∂ν))) := by
  obtain ⟨hS, hSn, hL⟩ := hlaw
  let m := ∫ w, w ∂ν
  have hm : 0 ≤ m := integral_nonneg_of_ae (hs.mono fun _ h => h ▸ zero_le_one)
  let r : ℝ≥0 := ⟨c*m, mul_nonneg hc hm⟩
  have hr : ENNReal.toNNReal (ENNReal.ofReal (c * ∫ w, w ∂ν)) = r := by
    change ((↑((c*m).toNNReal) : ENNReal).toNNReal) = r
    rw [ENNReal.toNNReal_coe]
    exact NNReal.eq (Real.coe_toNNReal _ (mul_nonneg hc hm))
  rw [hr]
  have hP : IsProbabilityMeasure (P.map S) := ⟨by
    rw [Measure.map_apply hS MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hQ : IsProbabilityMeasure Po(ℝ,r) := ⟨by
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  apply ext_of_laplace_eq
  · exact (ae_map_iff hS.aemeasurable (measurableSet_le measurable_const measurable_id)).mpr hSn
  · exact (ae_map_iff (p := fun x : ℝ => 0 ≤ x) Measurable.of_discrete.aemeasurable
      (measurableSet_le measurable_const measurable_id)).mpr (ae_of_all _ fun n => Nat.cast_nonneg n)
  · intro k
    rw [laplace, integral_map hS.aemeasurable (by fun_prop), hL _ (Nat.cast_nonneg k)]
    rw [poisson_laplace]
    congr 1
    have heq : (fun w : ℝ => Real.exp (-(k : ℝ)*w) - 1) =ᵐ[ν]
        fun w => (Real.exp (-(k : ℝ)) - 1)*w := by
      filter_upwards [hs] with w hw
      simp [hw]
    rw [integral_congr_ae heq, integral_const_mul]
    change c * ((Real.exp (-(k : ℝ)) - 1) * m) = c*m*(Real.exp (-(k : ℝ)) - 1)
    ring

theorem poissonMeasure_quota {b : ℝ} (hb : 0 ≤ b) (r : ℝ≥0) :
    Po(ℝ,r).real (Set.Iic b) = poisCDF ⌊b⌋₊ r := by
  rw [map_measureReal_apply Measurable.of_discrete measurableSet_Iic]
  have heq : (Nat.cast : ℕ → ℝ) ⁻¹' Set.Iic b = ↑(Finset.range (⌊b⌋₊ + 1)) := by
    ext n
    simp only [Set.mem_preimage, Set.mem_Iic, Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    exact (Nat.le_floor_iff hb).symm
  rw [heq, show (↑(Finset.range (⌊b⌋₊ + 1)) : Set ℕ) =
      ⋃ i ∈ Finset.range (⌊b⌋₊ + 1), ({i} : Set ℕ) from by ext; simp,
    measureReal_biUnion_finset
      (fun _ _ _ _ h => Set.disjoint_singleton.mpr h)
      (fun _ _ => measurableSet_singleton _), poisCDF, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [poissonMeasure_real_singleton, mul_div_assoc]

theorem poisson_bound_of_unit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c l : ℝ} (hc : 1 < c) (hl : 0 < l)
    (ν : Measure ℝ) (hs : ∀ᵐ w ∂ν, w = 1) (S : Ω → ℝ)
    (hlaw : PoissonSum P c ν S) (hb : 0 ≤ (∫ w, w ∂ν) - l) :
    let b := (∫ w, w ∂ν) - l
    let p := P.real {ω | S ω ≤ b}
    p ≤ Vinf c l ∧ (p = Vinf c l ↔ ∃ k : ℕ,
      b = k ∧ poisCDF k (c * (k + l)) = Vinf c l) := by
  let m := ∫ w, w ∂ν
  let b := m - l
  let p := P.real {ω | S ω ≤ b}
  let k := ⌊b⌋₊
  change p ≤ Vinf c l ∧ (p = Vinf c l ↔ ∃ k : ℕ,
    b = k ∧ poisCDF k (c * (k + l)) = Vinf c l)
  have hc₀ : 0 < c := by linarith
  have hkl : (k : ℝ) ≤ b := Nat.floor_le hb
  have hm : 0 ≤ m := by
    change 0 ≤ m-l at hb
    linarith
  let r : ℝ≥0 := ⟨c*m, mul_nonneg hc₀.le hm⟩
  have hr : ((↑((c*m).toNNReal) : ENNReal).toNNReal) = r := by
    rw [ENNReal.toNNReal_coe]
    exact NNReal.eq (Real.coe_toNNReal _ (mul_nonneg hc₀.le hm))
  have hmap := poissonSum_map_eq_poissonMeasure_of_unit hc₀.le ν hs S hlaw
  change P.map S = Po(ℝ, ((↑((c*m).toNNReal) : ENNReal).toNNReal)) at hmap
  rw [hr] at hmap
  have hp : p = poisCDF k (c*m) := by
    change P.real (S ⁻¹' Set.Iic b) = _
    rw [← map_measureReal_apply hlaw.1 measurableSet_Iic, hmap, poissonMeasure_quota hb]
    rfl
  have hle : c * ((k : ℝ) + l) ≤ c*m := mul_le_mul_of_nonneg_left (by
    change (k : ℝ) ≤ m-l at hkl
    linarith only [hkl]) hc₀.le
  have hq : c*((k : ℝ) + l) ∈ Set.Ici (0 : ℝ) := by
    change 0 ≤ c*((k : ℝ) + l)
    positivity
  have hq' : c*m ∈ Set.Ici (0 : ℝ) := hq.trans hle
  have hV := le_ciSup (poisson_benchmark_bddAbove hc₀ hl) k
  have hCDF := (poisCDF_strictAntiOn k).antitoneOn hq hq' hle
  refine ⟨hp.trans_le (hCDF.trans hV), ?_, ?_⟩
  · intro he
    have hk : b = k := by
      by_contra! hne
      have hk' : (k : ℝ) < b := lt_of_le_of_ne hkl hne.symm
      have hlt : c * ((k : ℝ) + l) < c*m := mul_lt_mul_of_pos_left (by
        change (k : ℝ) < m-l at hk'
        linarith only [hk']) hc₀
      have hm := (poisCDF_strictAntiOn k) hq hq' hlt
      have hpV : poisCDF k (c*m) = Vinf c l := hp.symm.trans he
      rw [hpV] at hm
      exact (not_lt_of_ge hV) hm
    refine ⟨k, hk, ?_⟩
    rw [← he, hp]
    congr 1
    change m-l = (k : ℝ) at hk
    nlinarith only [congrArg (fun y : ℝ => c*y) hk]
  · rintro ⟨j, hj, hjV⟩
    have hkj : k = j := by dsimp [k]; rw [hj, Nat.floor_natCast]
    rw [hp, hkj, ← hjV]
    congr 1
    change m-l = j at hj
    linarith only [congrArg (fun y : ℝ => c*y) hj]

end Chord
