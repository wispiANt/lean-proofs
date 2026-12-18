module

public import Nikiforov.Support
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
noncomputable section
open Matrix Finset Filter Set Topology
namespace Nikiforov.Balanced
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (z : ι → ℝ) (a b : ι)

def shift (t : ℝ) (i : ι) :=
  if i = a then z i - t else if i = b then z i + t else z i

omit [Fintype ι] in
@[simp] theorem shift_zero : shift z a b 0 = z := by
  ext i
  simp [shift]

omit [Fintype ι] in
theorem shift_add (s t : ℝ) :
    shift (shift z a b s) a b t = shift z a b (s+t) := by
  ext i
  simp only [shift]
  split_ifs <;> ring

theorem sum_shift (hne : a ≠ b) (t : ℝ) (f : ι → ℝ → ℝ) :
    ∑ i, f i (shift z a b t i) =
      (∑ i, f i (z i)) + (f a (z a-t)-f a (z a)) + (f b (z b+t)-f b (z b)) := by
  have he (i : ι) : f i (shift z a b t i) = f i (z i) +
      (if i=a then f a (z a-t)-f a (z a) else 0) +
      (if i=b then f b (z b+t)-f b (z b) else 0) := by
    by_cases ha : i=a
    · subst i; simp [shift,hne]
    by_cases hb : i=b
    · subst i; simp [shift,hne.symm]
    simp [shift,ha,hb]
  simp_rw [he,sum_add_distrib]
  simp

theorem form_eq (v : ι → ℝ) :
    form z v = (∑ i, Real.sqrt (z i)*v i)^2 - ∑ i, z i*v i^2 := by
  simp only [form,reduced,Matrix.sub_apply,vecMulVec_apply,Function.comp_apply,
    diagonal_apply, mul_sub, sub_mul, sum_sub_distrib]
  congr 1
  · rw [sq,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  apply sum_congr rfl
  intro i _
  simp [ite_mul,mul_ite]
  ring

variable (hy : 0 < z b) (h : z b < z a)
include hy h

theorem form_deriv (i : ι) :
    HasDerivAt (fun t => form (shift z a b t) (vec z i))
      (lam z i * (vec z i b ^ 2 / z b - vec z i a ^ 2 / z a)) 0 := by
  have hne : a ≠ b := by rintro rfl; exact lt_irrefl _ h
  have hx := hy.trans h
  have h₁ := ((hasDerivAt_id' (0:ℝ)).const_sub (z a)).sqrt (by simpa using hx.ne')
  have h₂ := ((hasDerivAt_id' (0:ℝ)).const_add (z b)).sqrt (by simpa using hy.ne')
  have hv : HasDerivAt (fun t => ∑ j, Real.sqrt (shift z a b t j)*vec z i j)
      (-1/(2*Real.sqrt (z a))*vec z i a + 1/(2*Real.sqrt (z b))*vec z i b) 0 := by
    simp_rw [sum_shift z a b hne _ (fun j x => Real.sqrt x * vec z i j)]
    simpa using! (((h₁.mul_const (vec z i a)).sub_const (Real.sqrt (z a)*vec z i a)).const_add
      (∑ j, Real.sqrt (z j)*vec z i j)).add
        ((h₂.mul_const (vec z i b)).sub_const (Real.sqrt (z b)*vec z i b))
  have hd : HasDerivAt (fun t => ∑ j, shift z a b t j * vec z i j ^ 2)
      (-vec z i a^2 + vec z i b^2) 0 := by
    simp_rw [sum_shift z a b hne _ (fun j x => x * vec z i j ^ 2)]
    simpa using! (((((hasDerivAt_id' (0:ℝ)).const_sub (z a)).mul_const (vec z i a^2)).sub_const
      (z a*vec z i a^2)).const_add (∑ j, z j * vec z i j^2)).add
      ((((hasDerivAt_id' (0:ℝ)).const_add (z b)).mul_const (vec z i b^2)).sub_const
        (z b*vec z i b^2))
  simp_rw [form_eq]
  convert ((hv.pow 2).sub hd) using 1
  simp only [shift_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have eq (j : ι) (hj : 0 < z j) :
      overlap z i * vec z i j / Real.sqrt (z j) =
        lam z i * (vec z i j^2 / z j) + vec z i j^2 := by
    have hs := Real.sqrt_pos.mpr hj
    field_simp
    have H := coordinate z i j
    have H' := congrArg (fun x => x * Real.sqrt (z j) * vec z i j) H
    nlinarith only [H', congrArg (fun x => x * overlap z i * vec z i j) (Real.sq_sqrt hj.le)]
  change _ = 2 * overlap z i * _ - _
  have ha := eq a hx
  have hb := eq b hy
  simp only [div_eq_mul_inv, mul_inv] at ha hb ⊢
  linarith only [ha,hb]

end Nikiforov.Balanced
