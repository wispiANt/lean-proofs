module
public import Critical.Variation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree MeasureTheory ProbabilityTheory
namespace Critical.Contact
variable {r t k d : ℕ} {p : Fin r → ℝ} {P : Data r} {a : ℝ}

variable {u : Cells r d} {b h : ℝ}

theorem phi_decay (x : ℝ) : |x| * φ x ≤ φ 0 := by
  have y : |x| ≤ exp (x^2/2) := by
    linarith [sq_nonneg (|x|-1),sq_abs x,add_one_le_exp (x^2/2)]
  have v := mul_le_mul_of_nonneg_right y (phi_pos x).le
  simp only [phi_formula] at v ⊢
  refine v.trans_eq ?_
  rw [mul_left_comm,← exp_add]
  congr 2
  ring

def speed (b v x h : ℝ) := if x ∈ interiorMass then
    φ ((1+h*b)*Function.invFun Φ x+h*v) * (b*Function.invFun Φ x+v) else 0

theorem speed_deriv (b v x h : ℝ) :
    HasDerivAt (fun y => warp (1+y*b) (y*v) x) (speed b v x h) h := by
  by_cases e : x ∈ interiorMass
  · simp only [speed,warp,ite_eq_left e]
    have a := ((((hasDerivAt_id' h).mul_const b).const_add 1).mul_const
      (Function.invFun Φ x)).add ((hasDerivAt_id' h).mul_const v)
    simpa only [one_mul,Pi.add_apply,Function.comp_def] using (Phi_deriv _).comp h a
  simp only [speed,warp,ite_eq_right e]
  exact hasDerivAt_const _ _

theorem speed_zero (b v x : ℝ) : speed b v x 0 = index x * (b*Function.invFun Φ x + v) := by
  unfold speed index
  split <;> simp

theorem speed_bound (b v x h : ℝ) (a : 1/2 < 1+h*b) :
    ‖speed b v x h‖ ≤ 2*(|b|+|v|)*φ 0 := by
  have p := phi_pos 0
  unfold speed
  split
  · let z := Function.invFun Φ x
    let t := (1+h*b)*z+h*v
    have l : 0 < 1+h*b := by linarith
    have g : |b*t+v| = (1+h*b)*|b*z+v| := by
      rw [show b*t+v=(1+h*b)*(b*z+v) by unfold t; ring,abs_mul,abs_of_pos l]
    have y := mul_le_mul_of_nonneg_left (abs_add_le (b*t) v) (phi_pos t).le
    rw [g,abs_mul] at y
    change ‖φ t * (b*z+v)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (phi_pos _)]
    linarith only [y,mul_le_mul_of_nonneg_left (phi_decay t) (abs_nonneg b),
      mul_le_mul_of_nonneg_right (phi_max t) (abs_nonneg v),
      mul_le_mul_of_nonneg_right a.le (mul_nonneg (phi_pos t).le (abs_nonneg (b*z+v)))]
  rw [norm_zero]; positivity

theorem perturbed_deriv (p : Fin r → ℝ) (P : Data r) (u : Cells r d) (b : ℝ) (i) :
    HasDerivAt (fun h => perturbed p P u b h i)
      (∫ x, index (terminal p P i x) * (b*Function.invFun Φ (terminal p P i x) +
        u i (pref d x)/σ (p i)) ∂law (p i)) 0 := by
  let v := fun x => u i (pref d x)/σ (p i)
  let f := terminal p P i
  let F := fun h x => warp (1+h*b) (h*v x) (f x)
  let G := fun h x => speed b (v x) (f x) h
  let B := fun x => 2*(|b|+|v x|)*φ 0
  have vc : Continuous v := (continuous_pref _).div_const _
  have fm : Measurable f := terminal_meas _ _ _
  have gm : AEStronglyMeasurable (G 0) (law (p i)) := by
    unfold G
    simp_rw [speed_zero]
    exact ((index_meas.comp fm).mul ((measurable_const.mul (inv_meas.comp fm)).add vc.measurable)).aestronglyMeasurable
  have w : {h : ℝ | 1/2 < 1+h*b} ∈ 𝓝 0 :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by norm_num)
  have g : Integrable (F 0) (law (p i)) := by
    simp only [F,zero_mul,add_zero,warp_base]
    exact terminal_int _ _ _
  have z := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) (bound := B)
    w (Eventually.of_forall fun h => (warp_meas fm (measurable_const.mul vc.measurable) _).aestronglyMeasurable)
    g gm (Eventually.of_forall fun x h a => speed_bound _ _ _ _ a)
    ((show Continuous B by unfold B; fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Eventually.of_forall fun _ _ _ => speed_deriv _ _ _ _)
  simpa only [G,speed_zero,F,f,v,perturbed] using z.2
end Critical.Contact
