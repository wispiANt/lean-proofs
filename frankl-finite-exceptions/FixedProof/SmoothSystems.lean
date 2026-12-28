module

public import FixedProof.Penalty
public import FixedProof.Masks
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

open Finset MeasureTheory Set intervalIntegral
open scoped ContDiff

namespace Nonlinear
noncomputable section

theorem smooth_saturation : ContDiff ℝ ∞ saturation := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (saturation_derivative t).differentiableAt, ?_⟩
  rw [show deriv saturation = fun t => Real.smoothTransition ((4 - t ^ 2) / 3) from
    funext fun t => (saturation_derivative t).deriv]
  exact Real.smoothTransition.contDiff.comp (((contDiff_const.sub (contDiff_id.pow 2)).div_const 3))

theorem smooth_slope (C₀ : ℝ) : ContDiff ℝ ∞ (slope C₀) := by
  unfold slope
  apply contDiff_const.mul
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have h : ContDiffAt ℝ ∞ (fun u : ℝ => 1 + u ^ 2) x :=
    (contDiff_const.add (contDiff_id.pow 2)).contDiffAt
  exact h.sqrt (by positivity)

theorem smooth_penalty (C₀ : ℝ) : ContDiff ℝ ∞ (fun p : ℝ × ℝ => penalty C₀ p.1 p.2) := by
  let f : (ℝ × ℝ) → ℝ → ℝ := fun p u =>
    Real.exp (slope C₀ p.1 * saturation (p.2 * u)) - 1
  have hx : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => slope C₀ p.1.1) :=
    (smooth_slope C₀).comp (contDiff_fst.comp contDiff_fst)
  have hu : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => saturation (p.1.2 * p.2)) :=
    smooth_saturation.comp ((contDiff_snd.comp contDiff_fst).mul contDiff_snd)
  have hf : ContDiff ℝ ∞ (Function.uncurry f) := ((hx.mul hu).exp).sub contDiff_const
  let I := Icc (0 : ℝ) 1
  have hc : IsCompact I := isCompact_Icc
  have hi : volume I ≠ ⊤ := hc.measure_ne_top
  have H := ContDiff.parametric_integral (𝕜 := ℝ) (μ := volume) hc (Subset.rfl : I ⊆ I) hi hf
  have eq (p : ℝ × ℝ) : penalty C₀ p.1 p.2 = p.2 * ∫ u in I, f p u := by
    unfold penalty I
    rw [integral_Icc_eq_integral_Ioc, ← integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have h := smul_integral_comp_mul_left
      (fun u => Real.exp (slope C₀ p.1 * saturation u) - 1) p.2 (a := 0) (b := 1)
    simpa [f, smul_eq_mul] using h.symm
  simp_rw [eq]
  exact contDiff_snd.mul H

theorem smooth_mask {r : ℕ} {δ α' α : ℝ} (hδ : 0 < δ) (i : Fin r) :
    ContDiff ℝ ∞ (mask δ α' α i) := by
  have hd : ContDiff ℝ ∞ (ratioDenom δ) := by
    unfold ratioDenom
    apply (contDiff_id.pow 2).add
    exact contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_id.pow 2).div_const _)))
  have ci : ContDiff ℝ ∞ (fun x : Fin r → ℝ => x i) := contDiff_apply ℝ (fun _ : Fin r => ℝ) i
  unfold mask radiusMask ratioMask
  apply (Real.smoothTransition.contDiff.comp (((ci.pow 2).sub contDiff_const).div_const _)).mul
  apply contDiff_prod
  intro j _
  apply Real.smoothTransition.contDiff.comp
  apply (ContDiff.sub contDiff_const ?_).div_const _
  exact ((contDiff_apply ℝ (fun _ : Fin r => ℝ) j).pow 2).div (hd.comp ci)
    (fun x => (ratioDenom_pos hδ (x i)).ne')

theorem smooth_systems {r : ℕ} {δ α' α C₀ : ℝ} (hδ : 0 < δ)
    {W : (Fin r → ℝ) → ℝ} (hW : ContDiff ℝ ∞ W) (i j : Fin r) :
    ContDiff ℝ ∞ (fun p : ℝ × (Fin r → ℝ) => nonlinearSystem C₀ δ α' α W i j p.1 p.2) ∧
    ContDiff ℝ ∞ (fun p : ℝ × (Fin r → ℝ) => linearSystem δ α' α W p.1 p.2) := by
  have row (l : Fin r) : ContDiff ℝ ∞ (rowWeight δ α' α W l) :=
    hW.mul (smooth_mask hδ l)
  have ci : ContDiff ℝ ∞ (fun p : ℝ × (Fin r → ℝ) => p.2 i) :=
    (contDiff_apply ℝ (fun _ : Fin r => ℝ) i).comp contDiff_snd
  have cj : ContDiff ℝ ∞ (fun p : ℝ × (Fin r → ℝ) => p.2 j) :=
    (contDiff_apply ℝ (fun _ : Fin r => ℝ) j).comp contDiff_snd
  have e : ContDiff ℝ ∞ (fun p : ℝ × (Fin r → ℝ) => p.1 - p.2 j) :=
    contDiff_fst.sub cj
  constructor
  · unfold nonlinearSystem
    apply ((row i).comp contDiff_snd).mul
    by_cases hij : j = i
    · simp only [hij, ite_true] at *
      exact contDiff_fst.add ((smooth_penalty C₀).comp₂ ci e)
    · simp only [if_neg hij]
      exact contDiff_fst.sub (((smooth_penalty C₀).comp₂ ci
        (contDiff_const.mul e)).div_const _)
  · unfold linearSystem remainderWeight
    exact ((hW.sub (ContDiff.sum fun l _ => row l)).comp contDiff_snd).mul contDiff_fst

end
end Nonlinear
