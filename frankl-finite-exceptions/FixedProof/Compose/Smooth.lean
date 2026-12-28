module

public import FixedProof.Compose.Weight
public import FixedProof.Scores.SplitD
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

/-! Normal smoothing along one direction keeps the bounds for a weight. -/
open MeasureTheory LastTools

namespace Last.Comp
open Last.Sc
variable {ι : Type*} [Fintype ι]

/-- the mean of `H (v + s Z u)`, `Z` standard normal -/
noncomputable def smo (s : ℝ) (u : ι → ℝ) (H : (ι → ℝ) → ℝ) (v : ι → ℝ) : ℝ := ∫ z, H (v + (s * z) • u) ∂gau

variable {H : (ι → ℝ) → ℝ} {C : ℝ} {s : ℝ} {u : ι → ℝ}

omit [Fintype ι] in
theorem smo_int (hc : Continuous H) (hb : ∀ x, |H x| ≤ C) (v : ι → ℝ) : Integrable (fun z => H (v + (s * z) • u)) gau := by
  refine (integrable_const C).mono' (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]; exact hb _

omit [Fintype ι] in
theorem smo_le (hb : ∀ x, |H x| ≤ C) (v : ι → ℝ) : |smo s u H v| ≤ C := by
  unfold smo
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb _)).trans_eq ?_
  simp

theorem smo_fderiv {n : ℕ} (h : Bw (n + 1) H C) (v : ι → ℝ) :
    DifferentiableAt ℝ (smo s u H) v ∧ ∀ ν, fderiv ℝ (smo s u H) v ν = smo s u (fun x => fderiv ℝ H x ν) v := by
  have hc : Continuous H := h.2.1.continuous
  have hop : ∀ x, ‖fderiv ℝ H x‖ ≤ C := fun x => ContinuousLinearMap.opNorm_le_bound _ h.C0 fun ν => by rw [Real.norm_eq_abs]; exact h.dle x ν
  have hm : AEStronglyMeasurable (fun z : ℝ => fderiv ℝ H (v + (s * z) • u)) gau := by
    refine Measurable.aestronglyMeasurable ?_
    exact (measurable_fderiv ℝ H).comp (by fun_prop)
  have hi : Integrable (fun z : ℝ => fderiv ℝ H (v + (s * z) • u)) gau :=
    (integrable_const C).mono' hm (Filter.Eventually.of_forall fun z => hop _)
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := gau) (F := fun x z => H (x + (s * z) • u)) (F' := fun x z => fderiv ℝ H (x + (s * z) • u))
    (x₀ := v) (bound := fun _ => C) (s := Set.univ) Filter.univ_mem (Filter.Eventually.of_forall fun x => (smo_int hc h.le x).aestronglyMeasurable) (smo_int hc h.le v) hm
    (Filter.Eventually.of_forall fun z x _ => hop _) (integrable_const C)
    (Filter.Eventually.of_forall fun z x _ => by
      have := (h.2.1 (x + (s * z) • u)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const ((s * z) • u))
      rw [ContinuousLinearMap.comp_id] at this
      exact this)
  refine ⟨key.differentiableAt, fun ν => ?_⟩
  have e : fderiv ℝ (smo s u H) v = ∫ z, fderiv ℝ H (v + (s * z) • u) ∂gau := key.fderiv
  rw [e, ContinuousLinearMap.integral_apply hi]; rfl

theorem Bw.smo : ∀ {n : ℕ} {H : (ι → ℝ) → ℝ}, Bw n H C → Bw n (smo s u H) C
  | 0, _, h => smo_le h
  | n + 1, H, h => ⟨smo_le h.1, fun v => (smo_fderiv h v).1, fun ν hν => by
      have : (fun x => fderiv ℝ (Comp.smo s u H) x ν) = Comp.smo s u fun x => fderiv ℝ H x ν := funext fun v => (smo_fderiv h v).2 ν
      rw [this]; exact (h.2.2 ν hν).smo⟩

/-- along a line -/
theorem Bw.tame (h : Bw 3 H C) (v u : ι → ℝ) (hu : ‖u‖ ≤ 1) : Tame (fun t : ℝ => H (v + t • u)) (fun t => fderiv ℝ H (v + t • u) u)
    (fun t => fderiv ℝ (fun x => fderiv ℝ H x u) (v + t • u) u) C C C where
  d1 t := line h.2.1 v u t
  d2 t := line (h.2.2 u hu).2.1 v u t
  b1 t := (h.2.2 u hu).le _
  b2 t := ((h.2.2 u hu).2.2 u hu).le _
  lip x y := by
    refine (((h.2.2 u hu).2.2 u hu).lip (v + y • u) (v + x • u)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ h.C0
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hu

end Last.Comp
