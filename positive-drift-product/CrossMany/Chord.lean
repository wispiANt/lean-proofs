module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import CrossMany.Statements
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open Real
namespace CrossMany.Heights
variable {b l z H : ℝ}
def mix (b x y : ℝ) := (1-b)*x+b*y
def g (b x : ℝ) := log (mix b 1 (exp x))
def gamma (b l : ℝ) := g b l/l
def slope (b x : ℝ) := b*exp x/mix b 1 (exp x)

@[simp] theorem g_zero (b : ℝ) : g b 0 = 0 := by
  simp [g,mix]

theorem mix_pos (b0 : 0 < b) (b1 : b < 1) (x : ℝ) : 0 < mix b 1 (exp x) :=
  add_pos (mul_pos (sub_pos.mpr b1) one_pos) (mul_pos b0 (exp_pos _))

theorem deriv_g (b0 : 0 < b) (b1 : b < 1) (x : ℝ) :
    HasDerivAt (g b) (slope b x) x := by
  exact (((hasDerivAt_exp x).const_mul b).const_add ((1-b)*1)).log (mix_pos b0 b1 x).ne'

theorem convex_g (b0 : 0 < b) (b1 : b < 1) : ConvexOn ℝ Set.univ (g b) := by
  apply MonotoneOn.convexOn_of_deriv convex_univ
  · exact fun x _ => (deriv_g b0 b1 x).continuousAt.continuousWithinAt
  · exact fun x _ => (deriv_g b0 b1 x).differentiableAt.differentiableWithinAt
  intro x _ y _ xy
  rw [(deriv_g b0 b1 x).deriv,(deriv_g b0 b1 y).deriv,slope,slope,
    div_le_div_iff₀ (mix_pos b0 b1 x) (mix_pos b0 b1 y)]
  unfold mix
  linarith only [mul_nonneg (mul_pos b0 (sub_pos.mpr b1)).le
    (sub_nonneg.mpr (exp_le_exp.mpr xy))]

theorem chord (b0 : 0 < b) (b1 : b < 1) (lp : 0 < l) (z0 : 0 ≤ z) (zl : z ≤ l) :
    g b z ≤ gamma b l*z := by
  have h := (convex_g b0 b1).2 (Set.mem_univ 0) (Set.mem_univ l)
    (sub_nonneg.mpr ((div_le_one lp).mpr zl)) (div_nonneg z0 lp.le) (by ring)
  rw [smul_eq_mul,smul_eq_mul,mul_zero,zero_add,div_mul_cancel₀ _ lp.ne',
    smul_eq_mul,smul_eq_mul,g_zero,mul_zero,zero_add] at h
  exact h.trans_eq (by unfold gamma; ring)

theorem lower (b0 : 0 < b) (b1 : b < 1) (z0 : 0 ≤ z) (z1 : z ≤ 1) :
    b*z+b*(1-b)*z^2/6 ≤ g b z := by
  let f := fun x => g b x - (b*x+b*(1-b)*x^2/6)
  have der (x : ℝ) : HasDerivAt f (slope b x - (b+b*(1-b)*x/3)) x := by
    convert (deriv_g b0 b1 x).sub (((hasDerivAt_id' x).const_mul b).add
      ((((hasDerivAt_id' x).pow 2).const_mul (b*(1-b))).div_const 6)) using 1
    ring
  have mono : MonotoneOn f (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x _ => (der x).continuousAt.continuousWithinAt
    · exact fun x _ => (der x).differentiableAt.differentiableWithinAt
    intro x hx
    obtain ⟨x0,x1⟩ := Set.mem_Icc.mp (interior_subset hx)
    rw [(der x).deriv,sub_nonneg,slope,le_div_iff₀ (mix_pos b0 b1 x)]
    have u : mix b 1 (exp x) ≤ 3 := by
      unfold mix
      nlinarith [exp_le_exp.mpr x1,exp_one_lt_d9]
    have w := mul_le_mul_of_nonneg_left u (mul_nonneg (mul_pos b0 (sub_pos.mpr b1)).le x0)
    have v := mul_le_mul_of_nonneg_left (add_one_le_exp x) (mul_pos b0 (sub_pos.mpr b1)).le
    unfold mix at *
    linarith only [w,v]
  have e := mono (Set.left_mem_Icc.mpr zero_le_one) ⟨z0,z1⟩ z0
  simpa [f] using e

theorem gamma_gap (b0 : 0 < b) (b1 : b < 1) (big : 3200 ≤ H) (hl : 1/(2*H) ≤ l) :
    b*(1-b)/(12*H) ≤ gamma b l-b := by
  have hp : 0 < H := by linarith
  have v : 0 < 1/(2*H) := by positivity
  have u : 1/(2*H) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have e := (lower b0 b1 v.le u).trans (chord b0 b1 (v.trans_le hl) v.le hl)
  apply le_of_mul_le_mul_right _ v
  linarith [show b*(1-b)/(12*H)*(1/(2*H)) = b*(1-b)*(1/(2*H))^2/6 by ring]

theorem gamma_upper (b0 : 0 < b) (b1 : b < 1) (lp : 0 < l) : gamma b l ≤ 1 := by
  rw [gamma,div_le_one lp,g,log_le_iff_le_exp (mix_pos b0 b1 _)]
  unfold mix
  nlinarith [add_one_le_exp l]

theorem upper (b0 : 0 < b) (b1 : b < 1) (z0 : 0 ≤ z) :
    g b z ≤ (b+b*(1-b)*(exp z-1))*z := by
  let u := b+b*(1-b)*(exp z-1)
  have der (x) : HasDerivAt (fun y => g b y-u*y) (slope b x-u) x := by
    convert (deriv_g b0 b1 x).sub ((hasDerivAt_id' x).const_mul u) using 1; ring
  have mono : AntitoneOn (fun y => g b y-u*y) (Set.Icc 0 z) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x _ => (der x).continuousAt.continuousWithinAt
    · exact fun x _ => (der x).differentiableAt.differentiableWithinAt
    intro x hx
    obtain ⟨x0,xz⟩ := Set.mem_Icc.mp (interior_subset hx)
    rw [(der x).deriv,sub_nonpos,slope,div_le_iff₀ (mix_pos b0 b1 x)]
    have v : 1 ≤ mix b 1 (exp x) := by unfold mix; nlinarith [add_one_le_exp x]
    have t := mul_le_mul_of_nonneg_left (exp_le_exp.mpr xz) (mul_pos b0 (sub_pos.mpr b1)).le
    have w := mul_le_mul_of_nonneg_left v
      (mul_nonneg (mul_pos b0 (sub_pos.mpr b1)).le (by linarith [add_one_le_exp z] : 0 ≤ exp z-1))
    unfold u mix at *
    linarith only [t,w]
  have e := mono (Set.left_mem_Icc.mpr z0) (Set.right_mem_Icc.mpr z0) z0
  simpa [u] using e
end CrossMany.Heights
