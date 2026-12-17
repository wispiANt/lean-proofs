module
public import YoungCube.Defs
public import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Real Set
namespace YoungCube

theorem secant {a b r : ℝ} (hb : 0 < b) (hab : b < a) (hr : 2 ≤ r) :
    a ^ r - b ^ r ≤ (a-b) * (a+b) ^ (r-1) := by
  have ha := hb.trans hab
  have hc := convexOn_rpow (p := r-1) (by linarith : 1 ≤ r-1)
  have h := hc.secant_mono_aux3 (show b ∈ Ici (0:ℝ) from hb.le)
    (show a+b ∈ Ici (0:ℝ) from by exact add_nonneg ha.le hb.le) hab (by linarith)
  rw [add_sub_cancel_right, add_sub_cancel_left, div_le_div_iff₀ ha hb] at h
  have aux (x : ℝ) (hx : 0 < x) : x ^ r = x ^ (r-1) * x := by
    simpa using Real.rpow_add_one hx.ne' (r-1)
  rw [aux a ha, aux b hb]
  linarith

theorem Dpos (s t : ℝ) : 0 < D s t := Real.rpow_pos_of_pos
  (mul_pos (by norm_num) (cosh_pos _)) _

private def gap (s t : ℝ) :=
  (exp (s/2*t) + exp (-(s/2)*t)) ^ (4/s) - exp (2*t) - exp (-2*t) - 2

private theorem gap_eq (s t : ℝ) :
    gap s t = D s t ^ 2 - 4 * cosh t ^ 2 := by
  unfold gap D
  rw [← Real.rpow_mul_natCast (by positivity), show 2/s * (↑(2:ℕ) : ℝ) = 4/s by push_cast; ring,
    cosh_eq, cosh_eq, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), neg_mul,
    show 2*t = t+t by ring, show -2*t = -t + -t by ring, exp_add, exp_add]
  have h : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
  linarith

theorem gap_mono {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 2) :
    MonotoneOn (fun t => D s t ^ 2 - 4 * cosh t ^ 2) (Ici 0) := by
  simp_rw [← gap_eq]
  have hd (t : ℝ) := ((((((hasDerivAt_id' t).const_mul (s/2)).exp.add
    ((hasDerivAt_id' t).const_mul (-(s/2))).exp).rpow_const
      (p := 4/s) (Or.inl (by dsimp; positivity))).sub
        ((hasDerivAt_id' t).const_mul 2).exp).sub
          ((hasDerivAt_id' t).const_mul (-2)).exp).sub_const 2
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [interior_Ici] at ht
  have ht' : 0 < t := ht
  have h := secant (exp_pos (-(s/2)*t))
    (exp_lt_exp.mpr (show -(s/2)*t < s/2*t by nlinarith))
    (show 2 ≤ 4/s by rw [le_div_iff₀ hs]; linarith)
  rw [← exp_mul, ← exp_mul, show s/2*t*(4/s) = 2*t by field_simp; ring,
    show -(s/2)*t*(4/s) = -2*t by field_simp; ring] at h
  rw [(hd t).deriv]
  dsimp
  have hcancel : s * (4/s) = 4 := mul_div_cancel₀ _ hs.ne'
  generalize (exp (s/2*t) + exp (-(s/2)*t)) ^ (4/s-1) = z at *
  linear_combination 2 * h - ((exp (s/2*t) - exp (-(s/2)*t)) * z / 2) * hcancel

end YoungCube
