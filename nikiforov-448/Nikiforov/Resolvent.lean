module

public import Nikiforov.Perron
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
open Complex Finset
namespace Nikiforov.Balanced

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (z : ι → ℝ) (r : ℝ)

def resolvent (j a : ι) : ℂ :=
  ∑ i, (vec z i j : ℂ) * vec z i a / (I - (lam z i / r : ℝ))

def coupling (a : ι) : ℂ :=
  ∑ i, ((overlap z i / r : ℝ) : ℂ) * vec z i a / (I - (lam z i / r : ℝ))

def den : ℂ := 1 - ∑ i, ((z i / r : ℝ) : ℂ) / (I + (z i / r : ℝ))

theorem shift_ne (x : ℝ) : I + (x : ℂ) ≠ 0 := by
  intro e
  simpa using congrArg Complex.im e

theorem diff_ne (x : ℝ) : I - (x : ℂ) ≠ 0 := by
  intro e
  simpa using congrArg Complex.im e

theorem resolvent_row (j a : ι) :
    (I + (z j / r : ℝ)) * resolvent z r j a =
      (if j=a then 1 else 0) + (Real.sqrt (z j) : ℂ) * coupling z r a := by
  have h : (if j=a then 1 else 0 : ℂ) = ∑ i, (vec z i j : ℂ) * vec z i a := by
    have h0 := power_entry z 0 j a
    simp only [pow_zero, mul_one, Matrix.one_apply] at h0
    by_cases h : j = a <;> simpa [h] using congrArg Complex.ofReal h0
  rw [h, resolvent, coupling, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have he : (((lam z i / r : ℝ) : ℂ) + (z j / r : ℝ)) * vec z i j =
      (Real.sqrt (z j) : ℂ) * (overlap z i / r : ℝ) := by
    norm_cast
    rw [← add_div, div_mul_eq_mul_div, coordinate, mul_div_assoc]
  have hn := diff_ne (lam z i / r)
  field_simp
  linear_combination (vec z i a : ℂ) * he

theorem resolve_coupling (hz : ∀ i, 0 ≤ z i) (a : ι) :
    den z r * coupling z r a =
      ((Real.sqrt (z a) / r : ℝ) : ℂ) / (I + (z a / r : ℝ)) := by
  have h : coupling z r a =
      ∑ j, ((Real.sqrt (z j) / r : ℝ) : ℂ) * resolvent z r j a := by
    simp_rw [resolvent, mul_sum]
    rw [sum_comm, coupling]
    apply sum_congr rfl
    intro i _
    simp only [overlap, dotProduct, Function.comp_apply, sum_div, Complex.ofReal_sum,
      Finset.sum_mul]
    apply sum_congr rfl
    intro j _
    push_cast
    ring
  rw [den, sub_mul, one_mul, sum_mul]
  conv_lhs => lhs; rw [h]
  rw [← sum_sub_distrib, sum_eq_single a]
  · have H := resolvent_row z r a a
    rw [ite_eq_left rfl] at H
    have hu : (Real.sqrt (z a) : ℂ)^2 = (z a : ℂ) := by exact_mod_cast Real.sq_sqrt (hz a)
    have hn := shift_ne (z a / r)
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hn).mpr
    rw [sub_mul, mul_assoc, mul_comm (resolvent _ _ _ _), H, div_mul_cancel₀ _ hn]
    push_cast
    rw [← hu]
    ring
  · intro j _ hj
    have H := resolvent_row z r j a
    rw [ite_eq_right hj, zero_add] at H
    have hu : (Real.sqrt (z j) : ℂ)^2 = (z j : ℂ) := by exact_mod_cast Real.sq_sqrt (hz j)
    rw [sub_eq_zero, div_mul_eq_mul_div, eq_div_iff (shift_ne _), mul_assoc, mul_comm (resolvent _ _ _ _), H]
    push_cast
    rw [← hu]
    ring
  · simp

def correction (a : ι) := (1 - I*resolvent z r a a) / ((z a/r : ℝ) : ℂ)

theorem correction_eq (hz : ∀ i, 0 ≤ z i) (a : ι) (ha : z a/r ≠ 0) :
    den z r * (I + (z a/r : ℝ))^2 * correction z r a =
      den z r * (I + (z a/r : ℝ)) - I := by
  have h := resolvent_row z r a a
  rw [ite_eq_left rfl] at h
  have hc := (eq_div_iff (shift_ne _)).mp (resolve_coupling z r hz a)
  have hu : (Real.sqrt (z a) : ℂ)*((Real.sqrt (z a)/r : ℝ) : ℂ) = ((z a/r : ℝ) : ℂ) := by
    norm_cast
    rw [← mul_div_assoc, ← sq, Real.sq_sqrt (hz a)]
  rw [correction, ← mul_div_assoc, div_eq_iff (ofReal_ne_zero.mpr ha)]
  linear_combination -I * den z r * (I + ((z a/r : ℝ) : ℂ)) * h -
    I * (Real.sqrt (z a) : ℂ) * hc - I * hu


def rest (a b : ι) : ℂ := ∑ i ∈ (univ.erase a).erase b,
  ((z i/r : ℝ) : ℂ) / (I + (z i/r : ℝ))

theorem den_eq (a b : ι) (hne : a ≠ b) :
    den z r = 1 - ((z a/r : ℝ) : ℂ)/(I+(z a/r : ℝ)) -
      ((z b/r : ℝ) : ℂ)/(I+(z b/r : ℝ)) - rest z r a b := by
  unfold den
  rw [← sum_erase_add _ _ (mem_univ a),
    ← sum_erase_add _ _ (mem_erase.mpr ⟨hne.symm,mem_univ b⟩)]
  unfold rest
  ring

def Z (x y : ℝ) (S : ℂ) := 1 + (x:ℂ)*y + (I+x)*(I+y)*S

private theorem algebra {x y : ℝ} {D F G S : ℂ}
    (hd : D = 1 - x/(I+(x:ℂ)) - y/(I+(y:ℂ)) - S)
    (hf : D*(I+(x:ℂ))^2*F = D*(I+x)-I)
    (hg : D*(I+(y:ℂ))^2*G = D*(I+y)-I) :
    Z x y S * (G-F) = ((x:ℂ)-y)*(1+S) := by
  have hx := shift_ne x
  have hy := shift_ne y
  have he : D * (I+x)*(I+y) = I*(I+x+ (I+y)) - (I+x)*(I+y)*(1+S) := by
    rw [hd]
    field_simp
    ring
  have hZ : Z x y S = -(D*(I+x)*(I+y)) := by
    rw [he,Z]
    linear_combination I_sq
  rw [hZ]
  apply mul_right_cancel₀ (mul_ne_zero hx hy)
  linear_combination (I+(y:ℂ))^2 * hf - (I+(x:ℂ))^2 * hg - ((x:ℂ)-y) * he

theorem correction_diff (hz : ∀ i, 0 ≤ z i) (a b : ι) (hne : a ≠ b)
    (hx : z a/r ≠ 0) (hy : z b/r ≠ 0) :
    Z (z a/r) (z b/r) (rest z r a b) * (correction z r b - correction z r a) =
      (((z a/r : ℝ) : ℂ) - (z b/r : ℝ)) * (1+rest z r a b) :=
  algebra (den_eq z r a b hne) (correction_eq z r hz a hx) (correction_eq z r hz b hy)

end Nikiforov.Balanced
