module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The two Poisson benchmark integrands are integrable on the positive
half-line after reflecting the negative argument. -/

open MeasureTheory Set

namespace Chord

noncomputable def poissonJIntegrand (δ v s : ℝ) : ℝ :=
  v*Real.exp ((1-δ)*s-v*(Real.exp s-1-s))

theorem continuous_poissonJIntegrand (δ v : ℝ) : Continuous (poissonJIntegrand δ v) := by
  unfold poissonJIntegrand
  fun_prop

theorem integrableOn_poissonJIntegrand_pos {δ v : ℝ} (hδ : 0 < δ) (hv : 0 < v) :
    IntegrableOn (poissonJIntegrand δ v) (Ioi 0) := by
  let B := 4/v
  have hB : 0 < B := by dsimp [B]; positivity
  have hc := continuous_poissonJIntegrand δ v
  have hsmall : IntegrableOn (poissonJIntegrand δ v) (Ioc 0 B) :=
    (hc.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have htail : IntegrableOn (poissonJIntegrand δ v) (Ioi B) := by
    have h := (integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) B).const_mul v
    apply h.mono_nonneg hc.aestronglyMeasurable
      (ae_of_all _ fun _ => mul_nonneg hv.le (Real.exp_pos _).le)
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi B) measurableSet_Ioi] with t ht
    have ht₀ := hB.trans (show B < t from ht)
    have ht₁ := (div_lt_iff₀ hv).mp (show B < t from ht)
    have hquad := Real.quadratic_le_exp_of_nonneg ht₀.le
    have hmul := mul_le_mul_of_nonneg_left hquad hv.le
    have hmul' := mul_le_mul_of_nonneg_right ht₁.le ht₀.le
    unfold poissonJIntegrand
    apply mul_le_mul_of_nonneg_left _ hv.le
    apply Real.exp_le_exp.mpr
    nlinarith only [hmul,hmul',mul_nonneg hδ.le ht₀.le]
  rw [← Ioc_union_Ioi_eq_Ioi hB.le]
  exact hsmall.union htail

theorem integrableOn_poissonJIntegrand_neg {δ v : ℝ} (hδ : δ ≤ 1) (hv : 0 < v) :
    IntegrableOn (fun t => poissonJIntegrand δ v (-t)) (Ioi 0) := by
  have h : δ-1-v < 0 := by linarith only [hδ,hv]
  have hi := (integrableOn_exp_mul_Ioi h 0).const_mul (v*Real.exp v)
  have hc := (continuous_poissonJIntegrand δ v).comp continuous_neg
  apply hi.mono_nonneg hc.aestronglyMeasurable
    (ae_of_all _ fun _ => mul_nonneg hv.le (Real.exp_pos _).le)
  apply ae_of_all
  intro t
  rw [mul_assoc, ← Real.exp_add]
  unfold poissonJIntegrand
  apply mul_le_mul_of_nonneg_left _ hv.le
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_nonneg hv.le (Real.exp_pos (-t)).le]

end Chord
