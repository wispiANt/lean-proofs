module
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Coefficient comparison for the branch Jacobians. -/
open Real
noncomputable section
namespace FirstFailure

def A (w : ℝ) := exp w - 1 - w
def Bnum (w : ℝ) := exp w * (w-1) + 1

def coeff (j : ℕ) : ℝ := 4^j - 1 - 3*j - 3^j*((j : ℝ)-1)

lemma coeff_nonneg (j : ℕ) (hj : 1 ≤ j) : 0 ≤ coeff j := by
  by_cases h : j ≤ 4
  · interval_cases j <;> norm_num [coeff]
  have hj' : 5 ≤ j := by omega
  induction j, hj' using Nat.le_induction with
  | base => norm_num [coeff]
  | succ j hj ih =>
    have he : coeff (j+1) = 4*coeff j + 9*j + ((j : ℝ)-4)*3^j := by
      simp only [coeff, pow_succ, Nat.cast_add, Nat.cast_one]
      ring
    rw [he]
    have : 0 ≤ (j : ℝ)-4 := by exact sub_nonneg.mpr (by exact_mod_cast (show 4 ≤ j by omega))
    exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (ih (by omega) (by omega))) (by positivity)) (mul_nonneg this (by positivity))

lemma series (x : ℝ) : HasSum (fun j : ℕ => x^j / j.factorial) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

lemma weighted (x : ℝ) :
    HasSum (fun j : ℕ => (j : ℝ)*(x^j / j.factorial)) (x * exp x) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  convert (series x).mul_left x using 1
  funext j
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

theorem taylor_pos {w : ℝ} (hw : 0 < w) : Bnum w < exp (w/3)*A w := by
  let x := w/3
  have hx : 0 < x := by unfold x; positivity
  have H := (((series (4*x)).sub (series x)).sub ((weighted x).mul_left 3)).sub
    ((weighted (3*x)).sub (series (3*x)))
  have H' := (hasSum_nat_add_iff' 1).mpr H
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    Nat.cast_zero, zero_mul] at H'
  have E : ∀ j : ℕ,
      ((4*x)^j / j.factorial - x^j / j.factorial - 3*(j*(x^j / j.factorial)) -
      (j*((3*x)^j / j.factorial) - (3*x)^j / j.factorial)) =
      coeff j * (x^j / j.factorial) := by
    intro j
    simp only [coeff, mul_pow]
    ring
  simp only [E] at H'
  have hp := H'.summable.tsum_pos (fun j => mul_nonneg (coeff_nonneg _ (by omega))
    (by positivity)) 4 (by
      apply mul_pos
      · norm_num [coeff]
      · positivity)
  rw [H'.tsum_eq, show 4*x = x+w by unfold x; ring, exp_add,
    show 3*x = w by unfold x; ring] at hp
  change Bnum w < exp x * A w
  unfold Bnum A
  rw [show w = 3*x by unfold x; ring] at *
  linarith

lemma A_pos {w : ℝ} (hw : 0 < w) : 0 < A w := by
  unfold A
  linarith [add_one_lt_exp hw.ne']

lemma Bnum_pos {w : ℝ} (hw : 0 < w) : 0 < Bnum w := by
  have h := mul_lt_mul_of_pos_left (add_one_lt_exp (neg_ne_zero.mpr hw.ne')) (exp_pos w)
  rw [← exp_add, add_neg_cancel, exp_zero] at h
  unfold Bnum
  linarith

lemma A_deriv (w : ℝ) : HasDerivAt A (exp w - 1) w :=
  ((hasDerivAt_exp w).sub_const 1).sub (hasDerivAt_id' w)

lemma Bnum_deriv (w : ℝ) : HasDerivAt Bnum (exp w * w) w := by
  convert ((hasDerivAt_exp w).mul ((hasDerivAt_id' w).sub_const 1)).add_const 1 using 1
  · rfl
  ring

def logRatio (a w : ℝ) := (1-a)*w + log (A w) - log (Bnum w)
def slope (a w : ℝ) := (1-a) + (exp w - 1)/A w - (exp w * w)/Bnum w

lemma logRatio_deriv (a : ℝ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (logRatio a) (slope a w) w := by
  unfold logRatio slope
  simpa only [mul_one, Pi.add_def, Pi.sub_def] using ((((hasDerivAt_id' w).const_mul (1-a)).add
    ((A_deriv w).log (A_pos hw).ne')).sub ((Bnum_deriv w).log (Bnum_pos hw).ne'))

lemma slope_deriv (a : ℝ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (slope a) (-(Bnum w)/A w^2 + exp w*A w/Bnum w^2) w := by
  have ha := ((hasDerivAt_exp w).sub_const 1).div (A_deriv w) (A_pos hw).ne'
  have hb := ((hasDerivAt_exp w).mul (hasDerivAt_id' w)).div (Bnum_deriv w) (Bnum_pos hw).ne'
  convert (ha.const_add (1-a)).sub hb using 1
  · rfl
  simp only [Pi.mul_apply]
  unfold Bnum A
  ring

theorem logRatio_convex (a : ℝ) : StrictConvexOn ℝ (Set.Ioi 0) (logRatio a) := by
  apply strictConvexOn_of_deriv2_pos (convex_Ioi _)
  · exact fun w hw => (logRatio_deriv a hw).continuousAt.continuousWithinAt
  rw [isOpen_Ioi.interior_eq]
  intro w hw
  have ha := A_pos hw
  have hb := Bnum_pos hw
  have he : deriv (logRatio a) =ᶠ[nhds w] slope a :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hw) (fun y hy => (logRatio_deriv a hy).deriv)
  change 0 < deriv (deriv (logRatio a)) w
  rw [he.deriv_eq, (slope_deriv a hw).deriv]
  have h := pow_lt_pow_left₀ (taylor_pos hw) hb.le (by decide : (3 : ℕ) ≠ 0)
  rw [mul_pow, ← exp_nat_mul, show (3 : ℕ)*(w/3) = w by push_cast; ring] at h
  field_simp
  linarith

end FirstFailure
