/-
The jet_mul proof adapts Mathlib/NumberTheory/ModularForms/QExpansion.lean.
Copyright (c) 2024 David Loeffler. Apache 2.0.
Adaptation to complex germs at zero with factorial division.
-/
module
public import Krivine.Bridge
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section

noncomputable section
open PowerSeries Metric
namespace Krivine

def jet (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / (n.factorial : ℂ)

-- Adapted from mathlib's ModularForm.qExpansion_mul calculation.
theorem jet_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet (f * g) = jet f * jet g := by
  ext n
  simp only [jet, coeff_mk, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,
    Finset.sum_div, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.cast_choose _ (by grind)]
  field_simp [Nat.factorial_ne_zero]

theorem jet_prod {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (k : ℕ) : jet (f * g ^ k) = jet f * jet g ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, jet_mul (hf.mul (hg.pow k)) hg, ih, mul_assoc, pow_succ]

theorem jet_sin : derivative (jet Complex.sin) = jet Complex.cos := by
  ext n
  rw [coeff_derivative, jet, jet, coeff_mk, coeff_mk, iteratedDeriv_succ',
    Complex.deriv_sin, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

theorem circle_formula (g ψ : PowerSeries ℂ) (p : ℂ → ℂ)
    (hp : AnalyticAt ℂ p 0) (h0 : constantCoeff ψ = 0)
    (hu : coeff 0 (jet p) ≠ 0) (hg : g * jet p = X)
    (hl : subst ψ g = X) (hr : subst g ψ = X) (n : ℕ) :
    ((n : ℂ) + 1) * coeff (n+1) (subst ψ (jet Complex.sin)) =
      iteratedDeriv n (Complex.cos * p ^ (n+1)) 0 / (n.factorial : ℂ) := by
  rw [lagrange _ _ _ _ _ jet_sin h0 hu hg hl hr n,
    ← jet_prod (f := Complex.cos) Complex.analyticAt_cos hp, jet, coeff_mk]

end Krivine

namespace Krivine

theorem circle_bound (g ψ : PowerSeries ℂ) (p : ℂ → ℂ)
    (hp : AnalyticAt ℂ p 0) (h0 : constantCoeff ψ = 0)
    (hu : coeff 0 (jet p) ≠ 0) (hg : g * jet p = X)
    (hl : subst ψ g = X) (hr : subst g ψ = X) (n : ℕ)
    {r M : ℝ} (hpos : 0 < r)
    (hd : DiffContOnCl ℂ (Complex.cos * p ^ (n+1)) (ball 0 r))
    (hb : ∀ z ∈ sphere (0 : ℂ) r, ‖(Complex.cos * p ^ (n+1)) z‖ ≤ M) :
    ‖((n : ℂ) + 1) * coeff (n+1) (subst ψ (jet Complex.sin))‖ ≤ M / r^n := by
  rw [circle_formula g ψ p hp h0 hu hg hl hr n, norm_div, Complex.norm_natCast]
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hpos hd hb
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < n.factorial), ← mul_div_right_comm, mul_comm M]
  exact h

end Krivine
