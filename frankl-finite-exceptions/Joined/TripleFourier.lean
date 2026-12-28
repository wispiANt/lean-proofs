module

public import Joined.TripleFourierMoments

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal Topology
namespace Window.Pairs
set_option maxHeartbeats 500000

private theorem phase_integral (p h : ℝ≥0) (x y : ℝ) :
    (∫ w : ℝ × ℝ, Complex.exp (↑(x*w.1 + y*w.2) * Complex.I)
      ∂(gaussianReal 0 p).prod (gaussianReal 0 h)) =
        ↑(Real.exp (-((p : ℝ)*x^2 + (h : ℝ)*y^2)/2)) := by
  have hphase (w : ℝ × ℝ) :
      Complex.exp (↑(x*w.1 + y*w.2) * Complex.I) =
        Complex.exp ((x : ℂ)*w.1*Complex.I) * Complex.exp ((y : ℂ)*w.2*Complex.I) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  simp_rw [hphase]
  rw [integral_prod_mul (fun z : ℝ => Complex.exp ((x : ℂ)*z*Complex.I)) (fun z : ℝ => Complex.exp ((y : ℂ)*z*Complex.I)), ← charFun_apply_real, ← charFun_apply_real,
    charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

private theorem phase_slope (x y r s : ℝ) (w : ℝ × ℝ) (t : ℝ) :
    let g (z : ℝ) := Complex.exp (↑((x+z*r)*w.1+(y+z*s)*w.2) * Complex.I)
    HasDerivAt g ((↑(r*w.1+s*w.2)*Complex.I)*g t) t := by
  intro g
  have ht := (hasDerivAt_id' t)
  have h := (((ht.mul_const r).const_add x).mul_const w.1).add
    (((ht.mul_const s).const_add y).mul_const w.2)
  rw [mul_comm]
  simpa only [one_mul, g, Pi.add_apply] using! (h.ofReal_comp.mul_const Complex.I).cexp

private theorem real_part {g : ℝ → ℂ} {d : ℂ} {t : ℝ} (h : HasDerivAt g d t) :
    HasDerivAt (fun z => (g z).re) d.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

theorem triple_fourier_inputs (p h : ℝ≥0) (r s C : ℝ) (hC : 0 ≤ C) :
    let μ := (gaussianReal 0 p).prod (gaussianReal 0 h)
    let L := 2 * (r^2 * (p : ℝ) + s^2 * (h : ℝ))
    let phase (x y : ℝ) (w : ℝ × ℝ) := Complex.exp (↑(x*w.1 + y*w.2) * Complex.I)
    let ρ (w : ℝ × ℝ) := (C : ℂ) * (↑(r*w.1+s*w.2) * Complex.I)
    let F (x y t : ℝ) := C * Real.exp (-((p : ℝ)*(x+t*r)^2 + (h : ℝ)*(y+t*s)^2)/2)
    Integrable ρ μ ∧ (∫ w, ‖ρ w‖ ∂μ) ≤ C*(1+L) ∧
    (∀ x y, AEStronglyMeasurable (phase x y) μ ∧ ∀ w, ‖phase x y w‖ = 1) ∧
    ∀ x y a b : ℝ,
      F (x+a) (y+b) 0 = (∫ w, (C : ℂ) * (phase x y w * phase a b w) ∂μ).re ∧
      deriv (F (x+a) (y+b)) 0 = (∫ w, ρ w * (phase x y w * phase a b w) ∂μ).re ∧
      Differentiable ℝ (F (x+a) (y+b)) ∧
      LipschitzWith (C*L).toNNReal (deriv (F (x+a) (y+b))) := by
  intro μ L phase ρ F
  let f (w : ℝ × ℝ) := r*w.1+s*w.2
  let k (w : ℝ × ℝ) := (↑(f w) * Complex.I : ℂ)
  obtain ⟨hi, he, hj, he'⟩ := triple_fourier_moments p h r s
  change Integrable (fun w => f w^2) μ at hi
  change Integrable (fun w => |f w|) μ at hj
  have hk (w) : ‖k w‖ = |f w| := by simp [k]
  have hr (w) : ‖ρ w‖ = C * |f w| := by
    change ‖(C : ℂ) * k w‖ = _
    simp [hk, abs_of_nonneg hC]
  have hρ : Integrable ρ μ :=
    (hj.const_mul C).mono' (by unfold ρ; fun_prop) (ae_of_all _ fun w => (hr w).le)
  have hn (x y w) : ‖phase x y w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  refine ⟨hρ, ?_, fun x y => ⟨by unfold phase; fun_prop, hn x y⟩, ?_⟩
  · simp_rw [hr]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left he' hC
  intro x y a b
  let G (t : ℝ) := phase (x+a+t*r) (y+b+t*s)
  let U (t : ℝ) (w : ℝ × ℝ) := (C : ℂ) * G t w
  let V (t : ℝ) (w : ℝ × ℝ) := ρ w * G t w
  let W (t : ℝ) (w : ℝ × ℝ) := ρ w * (k w * G t w)
  have hG (t w) : ‖G t w‖ = 1 := hn _ _ _
  have h0 (w) : G 0 w = phase x y w * phase a b w := by
    unfold G phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hu (t) : Integrable (U t) μ := by
    refine (integrable_const C).mono' (by unfold U G phase; fun_prop) (ae_of_all _ fun w => ?_)
    simp [U, hG, abs_of_nonneg hC]
  have hv (t w) : ‖V t w‖ = C * |f w| := by simp [V, hr, hG]
  have hw (t w) : ‖W t w‖ = C * f w ^ 2 := by
    simp only [W, norm_mul, hr, hk, hG, mul_one, mul_assoc, ← sq, sq_abs]
  have dh (t w) : HasDerivAt (fun z => G z w) (k w * G t w) t :=
    phase_slope _ _ _ _ _ _
  have hd (t : ℝ) : Integrable (V t) μ ∧
      HasDerivAt (fun z => ∫ w, U z w ∂μ) (∫ w, V t w ∂μ) t := by
    apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := U) (F' := V) (μ := μ) (bound := fun w => C * |f w|) (s := Set.univ)
      Filter.univ_mem (Filter.Eventually.of_forall fun z => (hu z).aestronglyMeasurable)
      (hu t) (by unfold V ρ G phase; fun_prop)
      (ae_of_all _ fun w z _ => (hv z w).le) (hj.const_mul C)
    refine ae_of_all _ fun w z _ => ?_
    have h1 := (dh z w).const_mul (C : ℂ)
    rw [← mul_assoc] at h1
    exact h1
  have hd' (t : ℝ) : Integrable (W t) μ ∧
      HasDerivAt (fun z => ∫ w, V z w ∂μ) (∫ w, W t w ∂μ) t := by
    exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := V) (F' := W) (μ := μ) (bound := fun w => C * f w ^ 2) (s := Set.univ)
      Filter.univ_mem (Filter.Eventually.of_forall fun z => (hd z).1.aestronglyMeasurable)
      (hd t).1 (by unfold W ρ k f G phase; fun_prop)
      (ae_of_all _ fun w z _ => (hw z w).le) (hi.const_mul C)
      (ae_of_all _ fun w z _ => (dh z w).const_mul (ρ w))
  have heq : F (x+a) (y+b) = fun t => (∫ w, U t w ∂μ).re := by
    funext t
    unfold U G phase μ F
    rw [integral_const_mul, phase_integral, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [heq]
  have hdv := fun t => real_part (hd t).2
  have deq : deriv (fun t => (∫ w, U t w ∂μ).re) =
      fun t => (∫ w, V t w ∂μ).re := funext fun t => (hdv t).deriv
  rw [deq]
  refine ⟨by simp only [U, h0], by simp only [V, h0], fun t => (hdv t).differentiableAt, ?_⟩
  have dw := fun t => real_part (hd' t).2
  have hL : 0 ≤ L := by unfold L; positivity
  apply lipschitzWith_of_nnNorm_deriv_le (fun t => (dw t).differentiableAt)
  intro t
  rw [(dw t).deriv]
  change (‖(∫ w, W t w ∂μ).re‖₊ : ℝ≥0) ≤ _
  apply NNReal.coe_le_coe.mp
  rw [Real.coe_toNNReal _ (by positivity), coe_nnNorm, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
  simp_rw [hw]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left he hC

end Window.Pairs
