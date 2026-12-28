module

public import ClockData
public import SixEarly

@[expose] public section

/-! Geometric mean rule for the transfer integral, uniformly in rank. -/
open Set
noncomputable section
namespace TwoColours.Cells

def weight (m n : ℕ) (x : ℝ) := x^m * (1-x)^n

private lemma pair (m n : ℕ) {a b x z : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hx : x ∈ Icc a b) (hz : z^2 ≤ weight m n a * weight m n b) :
    2*z ≤ weight m n x + weight m n (a+b-x) := by
  have h1 := hx.1
  have h2 := hx.2
  have h3 := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  have h4 : 0 ≤ b := ha.trans (h1.trans h2)
  have h5 := sub_nonneg.mpr hb
  have h6 := sub_nonneg.mpr ((h1.trans h2).trans hb)
  have hprod : z^2 ≤ weight m n x * weight m n (a+b-x) := by
    apply hz.trans
    unfold weight
    rw [mul_mul_mul_comm,← mul_pow,← mul_pow,
      mul_mul_mul_comm (x^m),← mul_pow,← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by nlinarith) _)
      (pow_le_pow_left₀ (by positivity) (by nlinarith) _) (by positivity)
      (pow_nonneg (by nlinarith) _)
  have hn : 0 ≤ weight m n x := mul_nonneg (pow_nonneg (ha.trans h1) _)
    (pow_nonneg (sub_nonneg.mpr (h2.trans hb)) _)
  have hn' : 0 ≤ weight m n (a+b-x) :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  nlinarith only [hn,hn',hprod,sq_nonneg (weight m n x - weight m n (a+b-x))]

theorem segment (m n : ℕ) {a b z : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hz : z^2 ≤ weight m n a * weight m n b) :
    (b-a)*z ≤ primitive (m+(n+1)) m b - primitive (m+(n+1)) m a := by
  let F := primitive (m+(n+1)) m
  have d (x : ℝ) : HasDerivAt F (weight m n x) x := by
    simpa only [F,weight,Nat.add_sub_cancel_left,Nat.add_sub_cancel] using
      primitive_deriv (m+(n+1)) m x
  let g := fun x => F (a+b-x) - F x + 2*z*x
  have dg (x : ℝ) : HasDerivAt g
      (weight m n (a+b-x)*(-1)-weight m n x+2*z) x := by
    refine ((((d _).comp x ((hasDerivAt_id' x).const_sub (a+b))).sub
      (d x)).add ((hasDerivAt_id' x).const_mul (2*z))).congr_deriv ?_
    ring
  have hg := fall hab (g := g) (fun x _ => (dg x).continuousAt.continuousWithinAt)
    (fun x _ => (dg x).hasDerivWithinAt)
    (fun x hx => by linarith only [pair m n ha hb (Ioo_subset_Icc_self hx) hz])
  simp only [g,add_sub_cancel_right,add_sub_cancel_left,F] at hg
  linarith

end TwoColours.Cells
