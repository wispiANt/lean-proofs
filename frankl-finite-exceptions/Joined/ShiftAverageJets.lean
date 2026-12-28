module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace Window.Pairs
noncomputable section

/-- Spatial differentiation of a compact interval average of translates,
as used in the grid-scale trial difference in §32.4. -/
theorem shift_average_jets {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → F) (m : ℕ) (hf : ContDiff ℝ m f) (d : E)
    (C : ℕ → ℝ)
    (hC : ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C i) :
    let A := fun x : E => ∫ s in Ioc (0 : ℝ) 1, f (x - s • d)
    ContDiff ℝ m A ∧
      ∀ i ≤ m, ∀ x, iteratedFDeriv ℝ i A x =
        ∫ s in Ioc (0 : ℝ) 1, iteratedFDeriv ℝ i f (x - s • d) := by
  let T (x : E) (s : ℝ) := x - s • d
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let p (x : E) (s : ℝ) := ftaylorSeries ℝ f (T x s)
  have hP : HasFTaylorSeriesUpToOn m (fun x => ∫ s, f (T x s) ∂μ)
      (fun x i => ∫ s, p x s i ∂μ) univ := by
    apply hasFTaylorSeriesUpToOn_integral_of_le_bound isOpen_univ (bound := fun i _ => C i)
    · intro x _ i hi
      have ht : Continuous (T x) := by dsimp [T]; fun_prop
      exact ((hf.continuous_iteratedFDeriv (by exact_mod_cast hi)).comp ht).aestronglyMeasurable
    · exact ae_of_all _ (fun s x _ i hi => hC i (by exact_mod_cast hi) (T x s))
    · intro i _
      exact integrableOn_const (by simp)
    · apply ae_of_all
      intro s
      apply hasFTaylorSeriesUpToOn_univ_iff.mpr
      have hshift : ContDiff ℝ m (fun x : E => x - s • d) := by fun_prop
      have he := (hf.comp hshift).ftaylorSeries
      have hEq : (fun x => p x s) = ftaylorSeries ℝ (fun x => f (T x s)) := by
        funext x i
        change iteratedFDeriv ℝ i f (x-s • d) = iteratedFDeriv ℝ i (fun x => f (x-s • d)) x
        rw [iteratedFDeriv_comp_sub']
      rw [hEq]
      exact he
  change ContDiff ℝ m (fun x => ∫ s, f (T x s) ∂μ) ∧ _
  have hh := hasFTaylorSeriesUpToOn_univ_iff.mp hP
  refine ⟨hh.contDiff, ?_⟩
  intro i hi x
  exact (hh.eq_iteratedFDeriv (by exact_mod_cast hi) x).symm

/-- The contrast bound passes through the trial average. In the difference
of two consecutive averages a derivative in the sum variable supplies
the additional grid step, without losing the contrast decay. -/
theorem trial_average_spatial_jets {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F]
    (f : ℝ × ℝ → F) (m : ℕ) (hf : ContDiff ℝ (m+1 : ℕ) f) (d : ℝ)
    (C c : ℝ) (hc : 0 ≤ c)
    (hC : ∀ i ≤ m+1, ∀ x : ℝ × ℝ, ‖iteratedFDeriv ℝ i f x‖ ≤ C * Real.exp (-c*x.1^2)) :
    let A := fun p : ℝ × ℝ => ∫ s in Ioc (0 : ℝ) 1, f (p - s • ((0 : ℝ), d))
    ContDiff ℝ (m+1 : ℕ) A ∧
      (∀ i ≤ m+1, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i A p‖ ≤ C * Real.exp (-c*p.1^2)) ∧
      (∀ i ≤ m, ∀ p : ℝ × ℝ,
        ‖iteratedFDeriv ℝ i (fun q => A q - A (q - (0,d))) p‖ ≤
          C * Real.exp (-c*p.1^2) * |d|) := by
  intro A
  have hC₀ : 0 ≤ C := by
    have h := hC 0 (by omega) (0,0)
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero,
      Real.exp_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hCB (i : ℕ) (hi : i ≤ m+1) (p : ℝ × ℝ) : ‖iteratedFDeriv ℝ i f p‖ ≤ C := by
    refine (hC i hi p).trans ?_
    exact mul_le_of_le_one_right hC₀ (Real.exp_le_one_iff.mpr (by
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sq_nonneg _)))
  obtain ⟨ha,hjets⟩ := shift_average_jets f (m+1) hf (0,d) (fun _ => C) hCB
  change ContDiff ℝ (m+1 : ℕ) A at ha
  have hA (i : ℕ) (hi : i ≤ m+1) (p : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ i A p‖ ≤ C * Real.exp (-c*p.1^2) := by
    rw [hjets i hi p]
    refine (norm_setIntegral_le_of_norm_le_const (C := C * Real.exp (-c*p.1^2))
      (by simp) ?_).trans_eq (by simp [Measure.real])
    intro s _
    simpa only [Prod.fst_sub, Prod.smul_fst, smul_zero, sub_zero] using
      hC i hi (p - s • ((0 : ℝ),d))
  refine ⟨ha,hA,?_⟩
  intro i hi p
  have hAd : ContDiff ℝ (m+1 : ℕ) (fun q : ℝ × ℝ => A (q-(0,d))) :=
    ha.comp (contDiff_id.sub contDiff_const)
  have hi' : (i : ℕ∞ω) < (m+1 : ℕ) := by exact_mod_cast (show i < m+1 by omega)
  have hj := ha.differentiable_iteratedFDeriv hi'
  have hshift : (fun q : ℝ × ℝ => A q - A (q-(0,d))) =
      A - fun q : ℝ × ℝ => A (q-(0,d)) := rfl
  rw [hshift, iteratedFDeriv_sub (ha.of_le hi'.le) (hAd.of_le hi'.le),
    iteratedFDeriv_comp_sub']
  let g (w : ℝ) := iteratedFDeriv ℝ i A (p.1,w)
  have hg (w : ℝ) : HasDerivAt g
      (fderiv ℝ (iteratedFDeriv ℝ i A) (p.1,w) (0,1)) w := by
    have hlin : HasDerivAt (fun w : ℝ => (p.1,w)) ((0 : ℝ),1) w :=
      (hasDerivAt_const w p.1).prodMk (hasDerivAt_id w)
    exact (hj (p.1,w)).hasFDerivAt.comp_hasDerivAt w hlin
  have hgb (w : ℝ) : ‖deriv g w‖ ≤ C * Real.exp (-c*p.1^2) := by
    rw [(hg w).deriv]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have hnext := hA (i+1) (by omega) (p.1,w)
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map] at hnext
    simpa using hnext
  have hLip := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun w _ => (hg w).differentiableAt) (fun w _ => hgb w)
    (mem_univ (p.2-d)) (mem_univ p.2)
  have hdiff : p.2 - (p.2-d) = d := by ring
  rw [hdiff, Real.norm_eq_abs] at hLip
  change ‖iteratedFDeriv ℝ i A p - iteratedFDeriv ℝ i A (p-(0,d))‖ ≤ _
  rw [show p - ((0 : ℝ), d) = (p.1, p.2-d) by ext <;> simp]
  simpa only [g, Pi.sub_apply, Prod.mk.eta, Prod.fst_sub, sub_zero, Prod.snd_sub] using hLip

end
end Window.Pairs
