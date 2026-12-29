module
public import Critical.Sections
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Real Set
namespace Critical.Cert
variable {s x q : ℝ}

theorem strong_convex (hs : s ∈ Ioo (1:ℝ) 2) :
    ConvexOn ℝ (Icc (0:ℝ) 1) (fun t => t^s-(s*(s-1)/2)*t^2) := by
  let f := fun t : ℝ => t^s-(s*(s-1)/2)*t^2
  let g := fun t : ℝ => s*t^(s-1)-s*(s-1)*t
  have a : 0 < s := by linarith [hs.1]
  have b := sub_pos.mpr hs.1
  have c : Continuous f := (continuous_id'.rpow_const (fun _ => Or.inr a.le)).sub (by fun_prop)
  have d (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt f (g t) t := by
    convert ((hasDerivAt_id' t).rpow_const (p := s) (.inl ht.1.ne')).sub
      (((hasDerivAt_id' t).pow 2).const_mul (s*(s-1)/2)) using 1
    unfold g; ring
  have e (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt g (s*(s-1)*(t^(s-2)-1)) t := by
    convert (((hasDerivAt_id' t).rpow_const (p := s-1) (.inl ht.1.ne')).const_mul s).sub
      ((hasDerivAt_id' t).const_mul (s*(s-1))) using 1
    rw [show s-1-1=s-2 by ring]; ring
  have m : MonotoneOn g (Ioo (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (fun t ht => (e t ht).continuousAt.continuousWithinAt)
    · exact fun t ht => (e t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have u := interior_subset ht
    rw [(e t u).deriv]
    apply mul_nonneg (mul_pos a b).le
    have v := rpow_le_rpow_of_exponent_ge u.1 u.2.le (by linarith [hs.2] : s-2 ≤ 0)
    simpa using v
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) c.continuousOn
  · rw [interior_Icc]; exact fun t ht => (d t ht).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro u hu v hv l
  rw [(d u hu).deriv,(d v hv).deriv]
  exact m hu hv l

theorem tangent (hs : s ∈ Ioo (1:ℝ) 2) {m y : ℝ} (hm : 0 < m) (hy : 0 ≤ y) :
    m^s + (s/2)*m^s*(y^2/m^2-1) ≥ y^s := by
  have a := rpow_one_add_le_one_add_mul_self (s := y^2/m^2-1) (p := s/2)
    (by linarith [div_nonneg (sq_nonneg y) (sq_nonneg m)]) (by linarith [hs.1]) (by linarith [hs.2])
  rw [add_sub_cancel,Real.div_rpow (sq_nonneg _) (sq_nonneg _),
    ← rpow_natCast_mul hy,← rpow_natCast_mul hm.le] at a
  push_cast at a
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at a
  linarith only [(div_le_iff₀ (rpow_pos_of_pos hm _)).mp a]

theorem variance_unit (hs : s ∈ Ioo (1:ℝ) 2) (hq : q ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) :
    ((1-q)*x+q)^2 + ((s-1)*q^(2-s))*((1-q)*q*(1-x)^2) ≤
      (((1-q)*x^s+q)^(1/s))^2 := by
  have a := hq.1
  have b := sub_pos.mpr hq.2
  have c := hx.1
  have u : 0 < s := by linarith [hs.1]
  let m := (1-q)*x+q
  let y := ((1-q)*x^s+q)^(1/s)
  let V := (1-q)*q*(1-x)^2
  have mv : q ≤ m := le_add_of_nonneg_left (mul_nonneg b.le c)
  have mp := a.trans_le mv
  have yp : 0 < y := by unfold y; positivity
  have v : 0 ≤ V := by unfold V; positivity
  have w := (strong_convex hs).2 hx (right_mem_Icc.mpr zero_le_one) b.le a.le (sub_add_cancel _ _)
  simp only [smul_eq_mul,one_rpow,one_pow,mul_one] at w
  have f : m^s+(s*(s-1)/2)*V ≤ (1-q)*x^s+q := by unfold m V; linarith only [w]
  have g := tangent hs mp yp.le
  rw [show y^s = (1-q)*x^s+q by unfold y; rw [← rpow_mul (by positivity),one_div,inv_mul_cancel₀ u.ne',rpow_one]] at g
  have e : (s-1)*V ≤ m^s*(y^2/m^2-1) := by
    apply le_of_mul_le_mul_left _ u
    linarith only [f,g]
  have z := mul_le_mul_of_nonneg_left e (rpow_nonneg mp.le (2-s))
  rw [← mul_assoc (m^(2-s)) (m^s),← rpow_add mp,sub_add_cancel,rpow_two,mul_sub,
    mul_div_cancel₀ _ (by positivity : m^2 ≠ 0)] at z
  have d := mul_le_mul_of_nonneg_right (rpow_le_rpow a.le mv (by linarith [hs.2] : 0 ≤ 2-s))
    (mul_nonneg (sub_nonneg.mpr hs.1.le) v)
  change m^2+_ * V ≤ y^2
  linarith only [d,z]
end Critical.Cert
