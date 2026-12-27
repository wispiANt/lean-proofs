module

public import Binomial

@[expose] public section

noncomputable section
open Finset Set MeasureTheory
namespace TwoColours.Binomial

def envelope (N d : ℕ) (δ : ℝ) :=
  prob N d 0 + ∫ x in Ioc 0 (Real.sqrt δ), max 0 (changeRate N d x)

lemma cont (N d : ℕ) : Continuous (changeRate N d) := by
  unfold changeRate speed
  fun_prop

lemma majorant (N d : ℕ) {u δ : ℝ} (hu : u ∈ Icc 0 δ) :
    prob N d u ≤ envelope N d δ := by
  let f := fun x : ℝ => prob N d (x^2)
  have hd (x : ℝ) : HasDerivAt f (changeRate N d x) x := by
    have he : HasDerivAt (fun x : ℝ => x^2) (2*x) x := by
      exact ((hasDerivAt_id' x).pow 2).congr_deriv (by norm_num)
    exact (diff N d _).comp x he
  have hi := (cont N d).intervalIntegrable (μ := volume) 0 (Real.sqrt u)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) hi
  simp only [f,Real.sq_sqrt hu.1,zero_pow (by decide : 2 ≠ 0)] at he
  unfold envelope
  rw [add_comm,← sub_le_iff_le_add,← he,← intervalIntegral.integral_of_le (Real.sqrt_nonneg δ)]
  have hc : Continuous (fun x => max 0 (changeRate N d x)) := continuous_const.max (cont N d)
  refine (intervalIntegral.integral_mono_on (Real.sqrt_nonneg _) hi
    (hc.intervalIntegrable _ _) (fun x _ => le_max_right _ _)).trans ?_
  exact intervalIntegral.integral_mono_interval le_rfl (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hu.2)
    (Filter.Eventually.of_forall fun _ => le_max_left _ _) (hc.intervalIntegrable _ _)

theorem sum_envelope (N : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (hd : δ < 1) :
    ∑ d ∈ range (N+1), envelope N d δ ≤ 1 + Real.sqrt (N*δ/(1-δ)) := by
  unfold envelope
  rw [sum_add_distrib,total]
  refine add_le_add le_rfl ?_
  have hi (d) (_ : d ∈ range (N+1)) :
      IntegrableOn (fun x => max 0 (changeRate N d x)) (Ioc 0 (Real.sqrt δ)) :=
    (continuous_const.max (cont N d)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← integral_finsetSum _ hi]
  refine le_trans (b := ∫ _x in Ioc 0 (Real.sqrt δ), Real.sqrt (N/(1-δ))) ?_ ?_
  · refine integral_mono_ae (integrable_finsetSum _ hi) (integrable_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact rate_bound N hx.1 ((pow_le_pow_left₀ hx.1.le hx.2 2).trans_eq (Real.sq_sqrt h0)) hd
  · rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,sub_zero,
      max_eq_left (Real.sqrt_nonneg _),← Real.sqrt_mul h0,← mul_div_assoc,mul_comm δ]

end TwoColours.Binomial
