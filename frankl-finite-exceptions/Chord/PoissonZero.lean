module

public import Chord.Defs
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The case of zero quota in (I_P), including rigidity for measures of infinite mass. -/

open MeasureTheory Filter
open scoped Topology

namespace Chord

private theorem poisson_candidate_zero_le {c l : ℝ} (hc : 0 < c) (hl : 0 < l) :
    Real.exp (-(c * l)) ≤ Vinf c l := by
  have hbounded : BddAbove (Set.range fun k : ℕ => poisCDF k (c * ((k : ℝ) + l))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hz : 0 ≤ c * ((k : ℝ) + l) := by positivity
    unfold poisCDF
    calc
      _ ≤ Real.exp (-(c * ((k : ℝ) + l))) * Real.exp (c * ((k : ℝ) + l)) :=
        mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hz _) (Real.exp_pos _).le
      _ = 1 := by rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _)]
  calc
    _ = poisCDF 0 (c * ((0 : ℕ) + l)) := by simp [poisCDF]
    _ ≤ Vinf c l := le_ciSup hbounded 0

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

theorem poisson_bound_zero {c l : ℝ} (hc : 1 < c) (hl : 0 < l)
    (ν : Measure ℝ) (hsupp : ∀ᵐ w ∂ν, w ∈ Set.Ioc (0 : ℝ) 1)
    (hfin : Integrable (fun w => w) ν)
    (S : Ω → ℝ) (hlaw : PoissonSum P c ν S)
    (hb : (∫ w, w ∂ν) - l = 0) :
    let p := P.real {ω | S ω ≤ 0}
    p ≤ Vinf c l ∧ (p = Vinf c l → ∀ᵐ w ∂ν, w = 1) := by
  let A := {ω | S ω ≤ 0}
  let p := P.real A
  change p ≤ Vinf c l ∧ (p = Vinf c l → ∀ᵐ w ∂ν, w = 1)
  obtain ⟨hS, hSn, hLaplace⟩ := hlaw
  have hA : MeasurableSet A := measurableSet_le hS measurable_const
  have hcpos : 0 < c := by linarith
  -- The weight is bounded by one, integrable, and strictly exceeds w on (0,1).
  let r : ℝ → ℝ := fun w => w + w * (1 - w)
  let e (n : ℕ) (w : ℝ) := 1 - Real.exp (-(n : ℝ) * w)
  have hr_meas : Measurable r := by fun_prop
  have he_meas (n : ℕ) : Measurable (e n) := by fun_prop
  have hr (w : ℝ) (hw : w ∈ Set.Ioc (0 : ℝ) 1) : 0 ≤ r w ∧ r w ≤ 1 ∧ r w ≤ 2 * w := by
    change 0 ≤ w + w * (1 - w) ∧ w + w * (1 - w) ≤ 1 ∧ w + w * (1 - w) ≤ 2 * w
    have h0 : 0 < w := hw.1
    have h1 : w ≤ 1 := hw.2
    exact ⟨by nlinarith [mul_nonneg h0.le (sub_nonneg.mpr h1)],
      by nlinarith [sq_nonneg (1 - w)], by nlinarith [sq_nonneg w]⟩
  have he (n : ℕ) (w : ℝ) (hw : 0 ≤ w) : 0 ≤ e n w ∧ e n w ≤ 1 ∧ e n w ≤ (n : ℝ) * w := by
    have hnonpos : -(n : ℝ) * w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hw
    have hle := Real.exp_le_one_iff.mpr hnonpos
    have hpos := Real.exp_pos (-(n : ℝ) * w)
    have htangent := Real.add_one_le_exp (-(n : ℝ) * w)
    dsimp [e]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hr_int : Integrable r ν :=
    (hfin.const_mul 2).mono_nonneg hr_meas.aestronglyMeasurable
      (hsupp.mono fun w hw => (hr w hw).1) (hsupp.mono fun w hw => (hr w hw).2.2)
  have he_int (n : ℕ) : Integrable (e n) ν :=
    (hfin.const_mul (n : ℝ)).mono_nonneg (he_meas n).aestronglyMeasurable
      (hsupp.mono fun w hw => (he n w hw.1.le).1)
      (hsupp.mono fun w hw => (he n w hw.1.le).2.2)
  have hdom (n : ℕ) : ∀ᵐ w ∂ν, ‖r w * e n w‖ ≤ r w := by
    filter_upwards [hsupp] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hr w hw).1 (he n w hw.1.le).1)]
    simpa using mul_le_mul_of_nonneg_left (he n w hw.1.le).2.1 (hr w hw).1
  have hdominated : Tendsto (fun n => ∫ w, r w * e n w ∂ν) atTop
      (𝓝 (∫ w, r w ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence r
      (fun n => (hr_meas.mul (he_meas n)).aestronglyMeasurable) hr_int hdom
    filter_upwards [hsupp] with w hw
    have hpos := hw.1
    have hprod : Tendsto (fun n : ℕ => (n : ℝ) * w) atTop atTop :=
      (tendsto_mul_const_atTop_of_pos hpos).mpr tendsto_natCast_atTop_atTop
    have hExp : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ) * w)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hprod)
    simpa [e] using (tendsto_const_nhds (x := r w)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hExp)
  have hp (n : ℕ) : p ≤ Real.exp (-c * ∫ w, r w * e n w ∂ν) := by
    let f : Ω → ℝ := fun ω => Real.exp (-(n : ℝ) * S ω)
    have hf_meas : Measurable f := by fun_prop
    have hf_int : Integrable f P :=
      (integrable_const (1 : ℝ)).mono_nonneg hf_meas.aestronglyMeasurable
        (ae_of_all _ fun _ => (Real.exp_pos _).le)
        (hSn.mono fun ω hw => Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hw))
    have hcomparison : A.indicator (1 : Ω → ℝ) ≤ᵐ[P] f :=
      ae_of_all _ fun ω => by
        by_cases h : ω ∈ A
        · have hω : S ω ≤ 0 := h
          rw [Set.indicator_of_mem h]
          exact Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg n)) hω)
        · rw [Set.indicator_of_notMem h]
          exact (Real.exp_pos _).le
    have hP := integral_mono_ae ((integrable_const (1 : ℝ)).indicator hA) hf_int hcomparison
    change (∫ ω, A.indicator (1 : Ω → ℝ) ω ∂P) ≤ _ at hP
    rw [integral_indicator_one hA] at hP
    have hneg : (fun w => Real.exp (-(n : ℝ) * w) - 1) = fun w => -(e n w) := by
      funext w
      simp only [e, neg_sub]
    have hr_mul_int := hr_int.mono ((hr_meas.mul (he_meas n)).aestronglyMeasurable)
      (hdom n |>.mono fun w h => h.trans (Real.le_norm_self _))
    have hle : (∫ w, r w * e n w ∂ν) ≤ ∫ w, e n w ∂ν :=
      integral_mono_ae hr_mul_int (he_int n) <| hsupp.mono fun w hw => by
        simpa using mul_le_mul_of_nonneg_right (hr w hw).2.1 (he n w hw.1.le).1
    change p ≤ ∫ ω, f ω ∂P at hP
    refine hP.trans ?_
    dsimp [f]
    rw [hLaplace _ (Nat.cast_nonneg n), hneg, integral_neg]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hle hcpos.le])
  have hp_bound : p ≤ Real.exp (-c * ∫ w, r w ∂ν) :=
    ge_of_tendsto' (Real.continuous_exp.continuousAt.tendsto.comp (hdominated.const_mul (-c))) hp
  have hl_eq : (∫ w, w ∂ν) = l := sub_eq_zero.mp hb
  have hge : l ≤ ∫ w, r w ∂ν := by
    rw [← hl_eq]
    exact integral_mono_ae hfin hr_int <| hsupp.mono fun w hw => by
      change w ≤ w + w * (1 - w)
      exact le_add_of_nonneg_right (mul_nonneg hw.1.le (sub_nonneg.mpr hw.2))
  have hV := poisson_candidate_zero_le hcpos hl
  refine ⟨hp_bound.trans ((Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hge hcpos.le])).trans hV), ?_⟩
  intro heq
  have hreverse : Real.exp (-(c * l)) ≤ Real.exp (-c * ∫ w, r w ∂ν) :=
    hV.trans (heq ▸ hp_bound)
  have hs : (∫ w, w ∂ν) = ∫ w, r w ∂ν := by
    rw [hl_eq]
    exact le_antisymm hge (by
      have hle := Real.exp_le_exp.mp hreverse
      by_contra! hn
      have hstrict := mul_lt_mul_of_pos_left hn hcpos
      linarith)
  have hpoint : (fun w : ℝ => w) ≤ᵐ[ν] r := hsupp.mono fun w hw => by
    change w ≤ w + w * (1 - w)
    exact le_add_of_nonneg_right (mul_nonneg hw.1.le (sub_nonneg.mpr hw.2))
  have hr_eq := (integral_eq_iff_of_ae_le hfin hr_int hpoint).mp hs
  filter_upwards [hsupp, hr_eq] with w hw hwr
  change w = w + w * (1 - w) at hwr
  have hz : w * (1 - w) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hw.1.ne') |>.symm

end Chord
