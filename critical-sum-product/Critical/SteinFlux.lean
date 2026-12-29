module
public import Critical.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Real Filter Topology MeasureTheory ProbabilityTheory
namespace Critical.Edge
variable {q h u z x y j B : ℝ} {n : ℕ}

def budget (v : ℝ) := 2+(10/v+2)^6

theorem barrier {v : ℝ} (hv : 0 < v) (l : v ≤ V q) (a : |h| ≤ 1)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (y : ℝ) :
    W y^6 + 2*op q h x y (y^5) (5*y^4) ≤ budget v := by
  let R := 10/v+2
  have r : 0 ≤ R := by unfold R; positivity
  have w := W_pos y
  have u : x*(1-x)/V q ≤ 1/v :=
    div_le_div₀ zero_le_one (by nlinarith [hx.1,hx.2]) hv l
  have b : y^4 ≤ W y^5 := by
    refine (le_abs_self _).trans ?_
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 4).trans
      (pow_le_pow_right₀ (W_one _) (by decide))
  have c : h*(1-x)*y^5 ≤ W y^5 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (sub_pos.mpr hx.2),abs_pow]
    exact (mul_le_of_le_one_left (by positivity) ((mul_le_of_le_one_left (sub_nonneg.mpr hx.2.le) a).trans
      (sub_le_self _ hx.1.le))).trans (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _)
  have d : W y^6 ≤ 1+y^6 := by
    unfold W
    rcases max_choice 1 |y| with e|e
    · rw [e,one_pow]; linarith [show 0 ≤ y^6 by positivity]
    rw [e,show |y|^6=y^6 by rw [show 6=2*3 by decide,pow_mul,pow_mul,sq_abs]]
    linarith
  have e : R*W y^5 ≤ W y^6+R^6 := by
    rcases le_total R (W y) with j|j
    · rw [pow_succ' _ 5]
      exact (mul_le_mul_of_nonneg_right j (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    rw [pow_succ' R 5]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w.le j 5) r).trans
      (le_add_of_nonneg_left (by positivity))
  have f := mul_le_mul u (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 5))
    (by positivity) (by positivity)
  unfold R at e
  unfold op budget
  simp only [div_eq_mul_inv] at e f ⊢
  linarith only [e,c,d,f]

structure Scale (n : ℕ) (u q h z : ℝ) : Prop where
  hq : q ∈ Set.Ioo (0:ℝ) 1
  hu : 0 ≤ u
  hv : u < n
  eq : (n:ℝ)*h^2*V q = 1
  offset : h*(u-n*q) = z

def coord (n : ℕ) (u h x : ℝ) := h*(n*x-u)
def flux (n : ℕ) (u h : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  h*(n-u)*((x-0)*atom u (n-u) x)*f (coord n u h x)

namespace Scale
variable (s : Scale n u q h z)
include s

theorem positive : 0 < V q := mul_pos s.hq.1 (sub_pos.mpr s.hq.2)
theorem x_eq (x : ℝ) : x = q + V q*h*(coord n u h x + z) := by
  rw [← s.offset,coord]
  linear_combination (q-x)*s.eq

theorem flux_cont {f : ℝ → ℝ} (c : Continuous f) : Continuous (flux n u h f) := by
  have a : Continuous (atom u (n-u)) :=
    (continuous_const.mul (continuous_id'.rpow_const (fun _ => Or.inr s.hu))).mul
      ((continuous_const.sub continuous_id').rpow_const fun _ => Or.inr (sub_nonneg.mpr s.hv.le))
  unfold flux coord
  fun_prop

omit s in
theorem flux_zero (f : ℝ → ℝ) : flux n u h f 0 = 0 := by simp [flux]
theorem flux_one (f : ℝ → ℝ) : flux n u h f 1 = 0 := by
  simp [flux,atom_one s.hu,(sub_pos.mpr s.hv).ne']

theorem flux_deriv {f : ℝ → ℝ} {df : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1)
    (g : HasDerivAt f df (coord n u h x)) :
    HasDerivAt (flux n u h f) (betaPDFReal (u+1) (n-u) x *
      op q h x (coord n u h x) (f (coord n u h x)) df) x := by
  have b := sub_nonneg.mpr s.hv.le
  have a := atom_deriv s.hu b hx 0
  rw [pdf_parent s.hu b hx,pdf_upper b hx] at a
  have y : HasDerivAt (coord n u h) (h*n) x := by
    simpa only [mul_one] using! ((((hasDerivAt_id' x).const_mul (n:ℝ)).sub_const u).const_mul h)
  convert (a.const_mul (h*(n-u))).mul (g.comp x y) using 1 <;> try rfl
  rw [pdf_upper b hx,op,show x*(1-x)/V q=x*(1-x)*(n*h^2) by
    rw [div_eq_iff s.positive.ne',mul_assoc _ (n*h^2),s.eq,mul_one]]
  have l := sub_pos.mpr hx.2
  simp only [Function.comp_apply,zero_mul]
  unfold coord
  field_simp
  ring
end Scale
end Critical.Edge
