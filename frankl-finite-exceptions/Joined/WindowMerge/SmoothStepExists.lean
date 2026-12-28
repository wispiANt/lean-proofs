module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology
namespace WindowMerge
theorem smooth_merge_step_exists (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) :
    ∃ (g : ℝ → ℝ) (M D : ℝ), Differentiable ℝ g ∧ Continuous (deriv g) ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ (∀ x, x ≤ -ε → g x = 0) ∧ (∀ x, ε ≤ x → g x = 1) ∧
      0 ≤ M ∧ 0 ≤ D ∧ (∀ t, |deriv g t| ≤ M) ∧
      (∀ x y, |deriv g x-deriv g y| ≤ D*|x-y|) ∧
      Integrable (deriv g) volume ∧ (∀ x, 0 ≤ deriv g x) ∧
      (∀ x, ε < |x| → deriv g x = 0) ∧ (∫ x, deriv g x) = 1 := by
  let g (x : ℝ) := Real.smoothTransition (x/ε)
  have hg : ContDiff ℝ (1+1) g := by
    unfold g
    exact (Real.smoothTransition.contDiff (n := 2)).comp (contDiff_id.div_const ε)
  have h₁ : ContDiff ℝ 1 (deriv g) := hg.deriv'
  have hd := hg.differentiable (by simp)
  have hzero (x : ℝ) (hx : x ≤ -ε) : g x = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  have hone (x : ℝ) (hx : ε ≤ x) : g x = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hε).mpr (by linarith))
  have hs (x : ℝ) (hx : ε < |x|) : deriv g x = 0 := by
    rcases lt_abs.mp hx with h|h
    · have he : g =ᶠ[𝓝 x] fun _ => 1 :=
        (lt_mem_nhds h).mono fun y hy => hone y hy.le
      rw [he.deriv_eq,deriv_const']
    · have he : g =ᶠ[𝓝 x] fun _ => 0 :=
        (gt_mem_nhds (show x < -ε by linarith)).mono fun y hy => hzero y hy.le
      rw [he.deriv_eq,deriv_const']
  have hsup : HasCompactSupport (deriv g) :=
    HasCompactSupport.intro (isCompact_Icc (a := -ε) (b := ε)) fun x hx =>
      hs x (lt_of_not_ge fun h => hx (abs_le.mp h))
  obtain ⟨M,hM⟩ := hsup.exists_bound_of_continuous h₁.continuous
  obtain ⟨D,hD⟩ := hsup.deriv.exists_bound_of_continuous (h₁.continuous_deriv le_rfl)
  have hm : Monotone g := Real.smoothTransition.monotone.comp
    (fun _ _ h => div_le_div_of_nonneg_right h hε.le)
  refine ⟨g,M,D,hd,h₁.continuous,fun _ => ⟨Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩,hzero,hone,(norm_nonneg _).trans (hM 0),
    (norm_nonneg _).trans (hD 0),fun t => by simpa using hM t,?_,
    h₁.continuous.integrable_of_hasCompactSupport hsup,fun _ => hm.deriv_nonneg,hs,?_⟩
  · intro x y
    simpa using (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => h₁.differentiable (by simp) t) (fun t _ => hD t) (mem_univ y) (mem_univ x)
  · have he (x : ℝ) (hx : x ∉ Ioc (-1 : ℝ) 1) : deriv g x = 0 := by
      apply hs
      by_contra! h
      exact hx ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he,
      ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
      intervalIntegral.integral_deriv_eq_sub (fun x _ => hd x)
        (h₁.continuous.intervalIntegrable _ _),hone _ hε₁.le,hzero _ (by linarith),sub_zero]
end WindowMerge
