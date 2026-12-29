module
public import Critical.TwoSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Real Filter Topology
namespace Critical.TwoRow
variable {x y d : ℝ}

theorem minor_cdf (x : ℝ) : minor (Φ x) = Φ (-|x|) := by
  rw [minor,show 1-Φ x = Φ (-x) by linarith [Phi_symm x]]
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos h,neg_neg,min_eq_left (Phi_strict.monotone (by linarith : x ≤ -x))]
  rw [abs_of_nonneg h,min_eq_right (Phi_strict.monotone (by linarith : -x ≤ x))]

theorem tail_upper (hx : x ≤ 0) : x^2 ≤ 2*(-log (Φ x)) := by
  let f := fun z : ℝ => log (Φ z)+z^2/2
  have m : StrictMono f := strictMono_of_deriv_pos fun z => by
    have p := (Phi_mem z).1
    rw [show deriv f z = _ from (((Phi_deriv z).log p.ne').add
      (((hasDerivAt_id' z).pow 2).div_const 2)).deriv]
    have d := (neg_lt_iff_pos_add.mp (show -z < φ z/Φ z by
      rw [lt_div_iff₀ p]; linarith [mills z]))
    norm_num
    linarith
  have w := m.monotone hx
  unfold f at w
  linarith [log_nonpos (Phi_mem 0).1.le (Phi_mem 0).2.le]

theorem phi_log_lower (x : ℝ) : -2-x^2/2 ≤ log (φ x) := by
  rw [phi_formula,log_mul (by positivity) (exp_pos _).ne',log_exp]
  have v := log_le_log (by norm_num : (0:ℝ) < 39/100) phi_scale.le
  have w := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < ((39:ℝ)/100)⁻¹)
  rw [log_inv] at w
  norm_num at w
  linarith

theorem tail_lower (hx : x ≤ 0) : -log (Φ x) ≤ 3+x^2 := by
  obtain ⟨y,h,g⟩ := exists_hasDerivAt_eq_slope Φ φ (by linarith : x-1 < x)
    Phi_cont.continuousOn (fun t _ => Phi_deriv t)
  rw [show x-(x-1)=1 by ring,div_one] at g
  have u := log_le_log (phi_pos y) (by linarith [(Phi_mem (x-1)).1] : φ y ≤ Φ x)
  nlinarith [phi_log_lower y,sq_nonneg (x+1),mul_nonneg (sub_nonneg.mpr h.1.le)
    (by linarith [h.2] : 0 ≤ -(y+(x-1)))]

theorem tail_phi (x : ℝ) : minor (Φ x)*(1+|x|) ≤ 10*φ x := by
  rw [minor_cdf]
  have e : φ (-|x|) = φ x := by simp [phi_formula]
  have h := mills (-|x|)
  rw [e] at h
  by_cases y : 1 ≤ |x|
  · linarith [mul_le_mul_of_nonneg_right y (Phi_mem (-|x|)).1.le,phi_pos x]
  have d : 1/9 ≤ φ x := by
    rw [phi_formula]
    have g : 1/2 ≤ exp (-x^2/2) := by
      nlinarith [add_one_le_exp (-x^2/2),sq_abs x,abs_nonneg x]
    linarith [mul_le_mul phi_scale.le g (by norm_num) (by positivity)]
  linarith [(Phi_mem (-|x|)).2]

theorem J_phi (x : ℝ) : J (minor (Φ x)) ≤ 20*φ x := by
  have l : √(1-log (minor (Φ x))) ≤ 2*(1+|x|) := by
    rw [minor_cdf]
    apply sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [tail_lower (neg_nonpos.mpr (abs_nonneg x)),abs_nonneg x,sq_abs x]⟩
  unfold J
  have v : 0 < minor (Φ x) := by rw [minor_cdf]; exact (Phi_mem _).1
  linarith [mul_le_mul_of_nonneg_left l v.le,tail_phi x]

theorem normal_step (hd : 0 < d) (h : d*(1+|x|) ≤ 1) :
    d*φ x/9 ≤ Φ x-Φ (x-d) := by
  obtain ⟨y,u,g⟩ := exists_hasDerivAt_eq_slope Φ φ (by linarith : x-d < x)
    Phi_cont.continuousOn (fun t _ => Phi_deriv t)
  rw [show x-(x-d)=d by ring,eq_div_iff hd.ne'] at g
  have a : d ≤ 1 := by linarith [mul_nonneg hd.le (abs_nonneg x)]
  have b : y^2 ≤ x^2+4 := by
    have z : |y| ≤ |x|+d := abs_le.mpr ⟨by linarith [u.1,neg_le_abs x],by linarith [u.2,le_abs_self x]⟩
    nlinarith [abs_nonneg y,sq_abs y,sq_abs x]
  have w : φ x ≤ 9*φ y := by
    rw [phi_formula,phi_formula,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ exp (2+ -y^2/2) := exp_le_exp.mpr (by linarith)
      _ ≤ _ := by
        rw [exp_add]
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        rw [show (2:ℝ)=1+1 by norm_num,exp_add]
        nlinarith [exp_one_lt_three,exp_pos 1]
  linarith [mul_le_mul_of_nonneg_left w hd.le]

def H (L w : ℝ) := min (J w) (√(1+L)*w)

theorem normal_gap {L : ℝ} (hd : 0 < d) (h : d*√(1+L) ≤ 1) :
    d*H L (minor (Φ x))/180 ≤ Φ x-Φ (x-d) := by
  rcases le_total (d*(1+|x|)) 1 with u|u
  · have b := (min_le_left (J (minor (Φ x))) (√(1+L)*minor (Φ x))).trans (J_phi x)
    unfold H
    linarith only [normal_step hd u,mul_le_mul_of_nonneg_left b hd.le]
  let v := 1/(1+|x|)
  have p : 0 < 1+|x| := by positivity
  have a : v ≤ d := (div_le_iff₀ p).mpr u
  have q : v*(1+|x|) = 1 := one_div_mul_cancel p.ne'
  have b : minor (Φ x) ≤ 10*v*φ x := by
    apply le_of_mul_le_mul_right _ p
    linarith only [tail_phi x,congrArg (fun t => t*φ x) q]
  have c : 0 < minor (Φ x) := by rw [minor_cdf]; exact (Phi_mem _).1
  have z := normal_step (show 0 < v by unfold v; positivity) q.le
  unfold H
  linarith only [c,b,z,Phi_strict.monotone (sub_le_sub_left a x),
    mul_le_mul_of_nonneg_right h c.le,
    mul_le_mul_of_nonneg_left (min_le_right (J (minor (Φ x))) (√(1+L)*minor (Φ x))) hd.le]
end Critical.TwoRow
