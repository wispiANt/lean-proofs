module
public import SignBounds.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section
namespace QuadraticSigns
variable {n : ℕ}

def χ (s x : Cube n) : ℝ := ∏ i, if s i then sign (x i) else 1

def coeff (f : Cube n → ℝ) (s : Cube n) : ℝ :=
  (∑ x, f x * χ s x) / Fintype.card (Cube n)

theorem orth (x y : Cube n) :
    ∑ s, χ s x * χ s y = if x = y then (Fintype.card (Cube n) : ℝ) else 0 := by
  unfold χ
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool) (fun i b =>
    (if b then sign (x i) else 1) * (if b then sign (y i) else 1))]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, one_mul]
  split
  · subst y
    have h (b : Bool) : sign b * sign b + 1 = 2 := by cases b <;> norm_num [sign]
    simp [h, Cube]
  · rename_i h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    generalize x i = a, y i = b at *
    cases a <;> cases b <;> norm_num [sign] at *

theorem inversion (f : Cube n → ℝ) (y : Cube n) :
    ∑ s, coeff f s * χ s y = f y := by
  unfold coeff
  simp_rw [div_mul_eq_mul_div, Finset.sum_mul, mul_assoc]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, orth]
  simp [mul_ite]

theorem parseval (f : Cube n → ℝ) :
    ∑ s, coeff f s ^ 2 = (∑ x, f x ^ 2) / Fintype.card (Cube n) := by
  calc
    _ = ∑ s, (∑ x, f x * (coeff f s * χ s x)) / Fintype.card (Cube n) := by
      apply Finset.sum_congr rfl
      intro s _
      simp_rw [mul_left_comm (f _) (coeff f s), ← Finset.mul_sum]
      rw [mul_div_assoc, ← coeff, sq]
    _ = _ := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, inversion, sq]

def flip (i : Fin n) (x : Cube n) : Cube n := fun j =>
  if j = i then !(x j) else x j

theorem flip_twice (i : Fin n) (x : Cube n) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i <;> simp [flip, h]

theorem flip_char (i : Fin n) (s x : Cube n) :
    χ s (flip i x) = (if s i then -1 else 1) * χ s x := by
  unfold χ
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => if s j then sign (x j) else 1) (Finset.mem_univ i),
    ← mul_assoc]
  congr 1
  · cases h : s i <;> cases k : x i <;> simp [flip, k, sign]
  · apply Finset.prod_congr rfl
    intro j hj
    simp [flip, (Finset.mem_erase.mp hj).1]

def diff (i : Fin n) (f : Cube n → ℝ) (x : Cube n) := (f x - f (flip i x))/2

theorem diff_coeff (i : Fin n) (f : Cube n → ℝ) (s : Cube n) :
    coeff (diff i f) s = if s i then coeff f s else 0 := by
  have h : ∑ x, f (flip i x) * χ s x = ∑ x, f x * χ s (flip i x) := by
    apply Fintype.sum_equiv (Equiv.mk (flip i) (flip i) (flip_twice i) (flip_twice i))
    intro x
    simp [flip_twice]
  unfold coeff diff
  simp only [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  simp only [sub_mul, Finset.sum_sub_distrib, h, flip_char]
  cases hs : s i <;> simp; ring

theorem flip_energy (f : Cube n → ℝ) :
    ∑ i, (∑ x, diff i f x ^ 2) / Fintype.card (Cube n) =
    ∑ s, (∑ i, if s i then (1 : ℝ) else 0) * coeff f s ^ 2 := by
  simp_rw [← parseval, diff_coeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_pow, ite_mul]
end QuadraticSigns
