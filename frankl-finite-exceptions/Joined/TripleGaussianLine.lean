module

public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Joined.TripleFourier

@[expose] public section

open MeasureTheory ProbabilityTheory
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_gaussian_line (p h : ℝ≥0) (r s C : ℝ) (hC : 0 ≤ C) (x y : ℝ) :
    let L := 2 * (r^2 * (p : ℝ) + s^2 * (h : ℝ))
    let f (t : ℝ) := C * Real.exp (-((p : ℝ)*(x+t*r)^2 + (h : ℝ)*(y+t*s)^2)/2)
    (∀ t, HasDerivAt f (deriv f t) t) ∧ (∀ t, |deriv f t| ≤ C*(1+L)) ∧
      LipschitzWith (C*L).toNNReal (deriv f) := by
  intro L f
  obtain ⟨hρ,hW,hm,hF⟩ := triple_fourier_inputs p h r s C hC
  have hf := (hF x y 0 0).2.2
  simp only [add_zero] at hf
  refine ⟨fun t => (hf.1 t).hasDerivAt,?_,hf.2⟩
  intro t
  have hg := (hF x y (t*r) (t*s)).2.1
  rw [show deriv f t = deriv (fun u => f (t+u)) 0 by rw [deriv_comp_const_add,add_zero]]
  simp only [f,add_mul,← add_assoc]
  rw [hg]
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
  simp only [norm_mul,(hm x y).2,(hm (t*r) (t*s)).2,mul_one]
  simpa only [norm_mul] using hW

end Window.Pairs
