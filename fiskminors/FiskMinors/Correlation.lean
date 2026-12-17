module

public import FiskMinors.Weighted
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
open Polynomial
namespace Fisk

def row (h : P) (t : ℂ) (i : ℕ) : ℂ := h.coeff i * t ^ i

private def cross (h g : P) (t : ℂ) (n d : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (n+1), row h t i * row g t (i+d)

/-- The correlation at distance d of the coefficients scaled by powers of t. -/
def corr (h : P) (t : ℂ) (d : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (h.natDegree+1), row h t i * row h t (i+d)

theorem corr_vanish (h : P) (t : ℂ) (d : ℕ) (hd : h.natDegree < d) :
    corr h t d = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  simp [row, coeff_eq_zero_of_natDegree_lt (p := h) (n := i+d) (by omega)]

private theorem cross_bound (h g : P) (t : ℂ) (d : ℕ) :
    cross h g t (h.natDegree+1) d = cross h g t h.natDegree d := by
  simp [cross, Finset.sum_range_succ (n := h.natDegree+1), row,
    coeff_eq_zero_of_natDegree_lt (p := h) (n := h.natDegree+1) (by omega)]

private theorem cross_left (h g : P) (t : ℂ) (n d : ℕ) :
    cross (X*h) g t (n+1) d = t * cross h g t n (d+1) := by
  rw [cross, Finset.sum_range_succ', cross, Finset.mul_sum]
  simp only [row, coeff_X_mul_zero, Complex.ofReal_zero, zero_mul, add_zero,
    coeff_X_mul, pow_succ]
  apply Finset.sum_congr rfl
  intro i _
  rw [show i+1+d = i+(d+1) by omega]
  ring

private theorem cross_right (h g : P) (t : ℂ) (n d : ℕ) :
    cross h (X*g) t n (d+1) = t * cross h g t n d := by
  rw [cross, cross, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.add_assoc]
  simp only [row, coeff_X_mul, pow_succ]
  ring

private theorem cross_shift (h : P) (t : ℂ) (d : ℕ) :
    cross h (X*h) t (h.natDegree+1) d = t * corr h t (if d=0 then 1 else d-1) := by
  cases d with
  | zero =>
    rw [show cross h (X*h) t (h.natDegree+1) 0 = cross (X*h) h t (h.natDegree+1) 0
        by simp [cross, mul_comm], cross_left]
    rfl
  | succ d =>
    rw [cross_right, cross_bound]
    rfl

theorem corr_mul (h : P) (t : ℂ) (a : ℝ) (d : ℕ) :
    corr ((X+C a)*h) t d = ((a:ℂ)^2+t^2)*corr h t d +
      a*t*(corr h t (d+1) + corr h t (if d=0 then 1 else d-1)) := by
  by_cases hz : h = 0
  · simp [hz, corr, row]
  have hd : ((X+C a)*h).natDegree = h.natDegree+1 := by
    rw [natDegree_mul (X_add_C_ne_zero a) hz, natDegree_X_add_C, Nat.add_comm]
  trans cross (X*h) (X*h) t (h.natDegree+1) d +
    a * cross (X*h) h t (h.natDegree+1) d +
    a * cross h (X*h) t (h.natDegree+1) d +
    (a:ℂ)^2 * cross h h t (h.natDegree+1) d
  · rw [corr, hd]
    simp only [cross, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [row, add_mul, coeff_add, coeff_C_mul, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  · rw [cross_left, cross_right, cross_left, cross_shift, cross_bound]
    unfold cross corr
    ring

private theorem sum_tri (n : ℕ) (F : ℕ → ℕ → ℂ) :
    (∑ k ∈ Finset.range (n+1), ∑ j ∈ Finset.range (k+1), F k j) =
    ∑ j ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n+1-j), F (i+j) j := by
  rw [Finset.sum_sigma' (σ := fun _ => ℕ), Finset.sum_sigma' (σ := fun _ => ℕ)]
  refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1-p.2⟩) (fun p _ => ⟨p.2+p.1, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at *
    omega
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at *
    omega
  · rintro ⟨k,j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    rw [Nat.sub_add_cancel (show j ≤ k by omega)]
  · rintro ⟨j,i⟩ _
    simp
  · rintro ⟨k,j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    rw [Nat.sub_add_cancel (show j ≤ k by omega)]

theorem val_U (u : ℕ → ℝ) (h : P) (t : ℂ) :
    val (U u h) (t^2) =
      ∑ j ∈ Finset.range (h.natDegree+1), (u j : ℂ) * corr h t (2*j) := by
  rw [val, U, series, eval₂_finsetSum]
  simp only [map_sum, eval₂_finsetSum, eval₂_monomial]
  rw [sum_tri]
  apply Finset.sum_congr rfl
  intro j hj
  rw [corr, Finset.mul_sum]
  refine Eq.trans ?_ (Finset.sum_subset (Finset.range_mono
    (Nat.sub_le (h.natDegree+1) j)) ?_)
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Complex.ofReal_mul, (show ∀ x, Complex.ofRealHom x = (x : ℂ) from fun _ => rfl), row, Nat.add_sub_cancel, ← pow_mul]
    rw [show i+j+j = i+2*j by omega, show 2*(i+j) = i+(i+2*j) by omega, pow_add]
    ring
  · intro i _ hi
    simp only [Finset.mem_range] at hi
    simp [row, coeff_eq_zero_of_natDegree_lt (p := h) (n := i+2*j) (by omega)]

theorem corr_C (a : ℝ) (t : ℂ) (d : ℕ) :
    corr (C a) t d = if d = 0 then (a : ℂ)^2 else 0 := by
  by_cases hd : d = 0
  · simp [hd, corr, row, sq]
  · rw [ite_eq_right hd, corr_vanish _ _ _ (by simp [Nat.pos_of_ne_zero hd])]

theorem val_U_of_le (u : ℕ → ℝ) (h : P) (t : ℂ) (n : ℕ) (hn : h.natDegree ≤ n) :
    val (U u h) (t^2) = ∑ j ∈ Finset.range (n+1), (u j : ℂ) * corr h t (2*j) := by
  rw [val_U]
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))
  intro j _ hj
  simp only [Finset.mem_range] at hj
  rw [corr_vanish h t _ (by omega), mul_zero]

end Fisk
