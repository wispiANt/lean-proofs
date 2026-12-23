module

public import Harmonic.Sharp
public import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.LogDeriv

@[expose] public section

open Metric Complex Set Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Harmonic

def dil (h g : ℂ → ℂ) (z : ℂ) := deriv g z / deriv h z

def mapping (h g : ℂ → ℂ) (z : ℂ) := h z + conj (g z)

/-- Normalized sense-preserving decompositions on the disk. -/
structure DiskMap (h g : ℂ → ℂ) : Prop where
  hh : AnalyticOnNhd ℂ h (ball 0 1)
  hg : AnalyticOnNhd ℂ g (ball 0 1)
  hd : ∀ z ∈ ball (0 : ℂ) 1, deriv h z ≠ 0
  hw : ∀ z ∈ ball (0 : ℂ) 1, ‖dil h g z‖ < 1
  h0 : h 0 = 0
  g0 : g 0 = 0
  h1 : deriv h 0 = 1

def speed (h g : ℂ → ℂ) (z : ℂ) :=
  (1-‖z‖^2)*‖deriv (dil h g) z‖ / (1-‖dil h g z‖^2)

theorem DiskMap.speed_le_one {h g : ℂ → ℂ} (m : DiskMap h g)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : speed h g z ≤ 1 := by
  have ha : AnalyticOnNhd ℂ (dil h g) (ball 0 1) := fun x hx =>
    (m.hg x hx).deriv.div (m.hh x hx).deriv (m.hd x hx)
  have hs := TauCeti.norm_deriv_div_one_sub_norm_sq_le ha.differentiableOn
    (fun x hx => by simpa using m.hw x hx) hz
  have hz' : ‖z‖ < 1 := by simpa using hz
  have hpos : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  unfold speed
  rw [mul_div_assoc, mul_comm]
  exact (le_div_iff₀ hpos).mp hs

def quadratic (t : ℝ) (z : ℂ) := t*z^2/2

theorem quadratic_deriv (t : ℝ) : deriv (quadratic t) = fun z : ℂ => (t:ℂ)*z := by
  funext z
  have H := ((((hasDerivAt_id' z).pow 2).const_mul (t : ℂ)).div_const 2).deriv
  unfold quadratic
  simp only [Pi.pow_apply] at H
  rw [H]
  ring

theorem quadratic_dil (t : ℝ) : dil id (quadratic t) = fun z : ℂ => (t:ℂ)*z := by
  ext1 z
  simp [dil, quadratic_deriv]

theorem quadratic_dil_deriv (t : ℝ) : deriv (dil id (quadratic t)) = fun _ : ℂ => (t : ℂ) := by
  rw [quadratic_dil]
  ext1 z
  simp

theorem quadratic_map {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) : DiskMap id (quadratic t) := by
  refine ⟨fun _ _ => analyticAt_id, fun z _ => ?_, by simp, ?_, rfl, by simp [quadratic], by simp⟩
  · exact (analyticAt_const.mul (analyticAt_id.pow 2)).div analyticAt_const (by norm_num)
  intro z hz
  rw [quadratic_dil, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  have hz' : ‖z‖ < 1 := by simpa using hz
  nlinarith

theorem quadratic_speed {t : ℝ} (ht : 0 ≤ t) : speed id (quadratic t) 0 = t := by
  simp [speed, quadratic_dil, abs_of_nonneg ht]

end Harmonic
