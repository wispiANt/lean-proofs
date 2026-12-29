module

public import Myers.Induction

@[expose] public section

/-! Both kernels, in rational coordinates. -/
namespace Myers.K7
open Finset
variable (o : Bool) (s h : ℕ)

def Z (x y : ℚ) := if o then Zo s h x y else Ze s h x y
def U (x : ℚ) := Z o s h x (R s h)
def A (x y : ℚ) := U o s h x - Z o s h x y
def F (t a b : ℚ) := U o s h t + A o s h (a-t) b + A o s h (b-t) a - U o s h (a+b)

theorem Z_symm (x y : ℚ) : Z o s h x y = Z o s h y x := by
  cases o
  · exact Ze_symm s h x y
  change Zo s h x y = Zo s h y x
  unfold Zo
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [show h + 1 - 1 - j = h - j by omega, show h - (h - j) = j by omega, mul_comm]

def coeff (x : ℚ) (i : ℕ) := if o then min x (R s i) else dl s x i

theorem coeff_nonneg {x : ℚ} (hx : 0 ≤ x) (i : ℕ) : 0 ≤ coeff o s x i := by
  unfold coeff
  split
  · exact le_min hx (by positivity)
  · exact dl_nonneg hx _

theorem coeff_mono (i : ℕ) : Monotone (fun x => coeff o s x i) := by
  intro x y hxy
  simp only [coeff]
  split
  · exact min_le_min_right _ hxy
  cases i with
  | zero => exact min_le_min_right _ hxy
  | succ i =>
    have hR : (R s i : ℚ) ≤ R s (i+1) := by exact_mod_cast R_mono s (Nat.le_succ i)
    simp only [dl]
    grind

theorem Z_sum (x y : ℚ) :
    Z o s h x y = ∑ i ∈ range (h+1), coeff o s x i * min y (R s (h-i)) := by
  cases o <;> rfl

theorem A_sum (x y : ℚ) :
    A o s h x y = ∑ i ∈ range (h+1),
      (coeff o s (R s h) i - coeff o s y i) * min x (R s (h-i)) := by
  rw [A,U,Z_symm o s h x,Z_symm o s h x,Z_sum,Z_sum,← sum_sub_distrib]
  simp only [sub_mul]

theorem coeff_cap (y : ℚ) {i : ℕ} (hi : i ∈ range (h+1)) :
    coeff o s y i ≤ coeff o s (R s h) i := by
  have hR : (R s i : ℚ) ≤ R s h := by
    exact_mod_cast R_mono s (Nat.le_of_lt_succ (mem_range.mp hi))
  rcases le_total y (R s h : ℚ) with he|he
  · exact coeff_mono o s i he
  unfold coeff
  split
  · simp [min_eq_right hR, min_eq_right (hR.trans he)]
  cases i with
  | zero => simp [dl,min_eq_right hR,min_eq_right (hR.trans he)]
  | succ i =>
    have hr : (R s i : ℚ) ≤ R s h :=
      le_trans (by exact_mod_cast R_mono s (Nat.le_succ i)) hR
    simp [dl,min_eq_right hR,min_eq_right (hR.trans he),min_eq_right hr,min_eq_right (hr.trans he)]
