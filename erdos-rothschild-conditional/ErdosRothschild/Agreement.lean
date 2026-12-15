module

public import Mathlib
public import ErdosRothschild.Optimisation

@[expose] public section

/-!
# Agreement of `H` with (5.2) divided by `2^C(j)`

Outside exponent `L Σbᵢ + Σ_{i<h} bᵢ bₕ − C(j)` when `Σbᵢ + L = j`.
-/

namespace ErdosRothschild.Optimisation

open Finset

theorem two_mul_C (x : ℤ) : 2 * C x = x * (x - 1) := by
  unfold C
  exact Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_pred_self x))

/-- Pair sum `Σ_{i<h} bᵢ bₕ`. -/
def P {r : ℕ} (b : Fin r → ℤ) : ℤ := ∑ i, ∑ h, if i < h then b i * b h else 0

theorem two_mul_P {r : ℕ} (b : Fin r → ℤ) :
    2 * P b = (∑ i, b i) ^ 2 - ∑ i, b i ^ 2 := by
  have split : ∀ i h : Fin r, b i * b h = (if i < h then b i * b h else 0)
      + (if h < i then b h * b i else 0) + (if i = h then b i * b h else 0) := by
    intro i h
    rcases lt_trichotomy i h with c | c | c
    · simp [c, ne_of_lt c, not_lt.mpr c.le]
    · subst c; simp
    · simp [c, ne_of_gt c, not_lt.mpr c.le, mul_comm]
  have hsq : (∑ i, b i) ^ 2 = ∑ i, ∑ h, b i * b h := by rw [sq, Finset.sum_mul_sum]
  have hsym : ∑ i : Fin r, ∑ h : Fin r, (if h < i then b h * b i else 0) = P b := by
    unfold P; rw [Finset.sum_comm]
  have hdiag : ∑ i : Fin r, ∑ h : Fin r, (if i = h then b i * b h else 0) = ∑ i, b i ^ 2 := by
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_ite_eq]; simp [sq]
  rw [hsq, Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun h _ => split i h))]
  rw [show (∑ i : Fin r, ∑ h : Fin r, ((if i < h then b i * b h else 0)
      + (if h < i then b h * b i else 0) + (if i = h then b i * b h else 0)))
      = P b + ∑ i : Fin r, ∑ h : Fin r, (if h < i then b h * b i else 0)
        + ∑ i : Fin r, ∑ h : Fin r, (if i = h then b i * b h else 0) by
      unfold P; simp only [Finset.sum_add_distrib], hsym, hdiag]
  ring

/-- **Agreement with (5.2) / 2^C(j).** -/
theorem H_eq_52 {r L : ℕ} {j : ℤ} (b : Fin r → ℤ) (hsum : ∑ i, b i + L = j) :
    H r L b = (2 : ℚ) ^ ((L : ℤ) * ∑ i, b i + P b - C j) * (∑ i, (2 : ℚ) ^ (-b i)) ^ L := by
  unfold H
  congr 2
  subst hsum
  have hCL := two_mul_C (L : ℤ)
  have hCj := two_mul_C (∑ i, b i + (L : ℤ))
  have hP := two_mul_P b
  have h2 : 2 * ∑ i, C (b i) = ∑ i, b i ^ 2 - ∑ i, b i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; rw [two_mul_C]; ring
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0)
  linear_combination (-1 : ℤ) * hCL - h2 - hP + hCj

end ErdosRothschild.Optimisation
