module

public import FiskMinors.Defs
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
open Polynomial
namespace Fisk

theorem coeff_series (n : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    (series n a).coeff k = if k ≤ n then a k else 0 := by
  rw [series, finsetSum_coeff]
  simp [coeff_monomial, Finsupp.single_apply]

theorem coeff_U (u : ℕ → ℝ) (h : P) (k : ℕ) :
    (U u h).coeff k = ∑ j ∈ Finset.range (k+1), u j * h.coeff (k-j) * h.coeff (k+j) := by
  rw [U, coeff_series]
  split
  · rfl
  · symm
    apply Finset.sum_eq_zero
    intro j _
    rw [coeff_eq_zero_of_natDegree_lt (p := h) (n := k+j) (by omega), mul_zero]

theorem coeff_Dw (w : ℕ → ℝ) (f g : P) (k : ℕ) (hk : k ≤ f.natDegree) :
    (Dw w f g).coeff k = ∑ j ∈ Finset.range (k+1), w j *
      (f.coeff (k+1+j) * g.coeff (k-j) - f.coeff (k-j) * g.coeff (k+1+j)) := by
  rw [Dw, coeff_series, ite_eq_left hk]

private theorem sum_delta (w A : ℕ → ℝ) (k : ℕ) (hk : A (k+1) = 0) :
    (∑ j ∈ Finset.range (k+1), w j * (A j - A (j+1))) =
    ∑ j ∈ Finset.range (k+1), delta w j * A j := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_range_succ' (fun j => w j * A j), Finset.sum_range_succ
    (fun j => w j * A (j+1)), Finset.sum_range_succ' (fun j => delta w j * A j)]
  simp only [hk, delta, sub_mul, Finset.sum_sub_distrib]
  ring

theorem Dw_delete (w : ℕ → ℝ) (a : ℝ) (h : P) :
    Dw w ((X + C a) * h) h = U (delta w) h := by
  by_cases hz : h = 0
  · subst h
    ext k
    simp [Dw, coeff_series, coeff_U]
  have hd := natDegree_mul (X_add_C_ne_zero a) hz
  rw [natDegree_X_add_C] at hd
  ext k
  rw [coeff_U]
  by_cases hk : k ≤ ((X + C a) * h).natDegree
  · rw [coeff_Dw _ _ _ _ hk]
    let A := fun j => (X * h).coeff (k+1-j) * h.coeff (k+j)
    trans ∑ j ∈ Finset.range (k+1), w j * (A j - A (j+1))
    · apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      dsimp [A]
      rw [add_mul, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul,
          show k+1+j = k+j+1 by omega, show k+1-j = k-j+1 by omega,
          show k+1-(j+1) = k-j by omega, ← Nat.add_assoc k j 1, coeff_X_mul, coeff_X_mul]
      ring
    · rw [sum_delta w A k (by simp [A])]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      dsimp [A]
      rw [show k+1-j = k-j+1 by omega, coeff_X_mul, mul_assoc]
  · rw [Dw, coeff_series, ite_eq_right hk]
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [coeff_eq_zero_of_natDegree_lt (p := h) (n := k+j) (by omega), mul_zero]

theorem coeff_U_zero {u : ℕ → ℝ} (hu : u 0 = 1) (h : P) :
    (U u h).coeff 0 = h.coeff 0 ^ 2 := by
  simp [coeff_U, hu, sq]

theorem coeff_U_top {u : ℕ → ℝ} (hu : u 0 = 1) (h : P) :
    (U u h).coeff h.natDegree = h.leadingCoeff ^ 2 := by
  rw [coeff_U, Finset.sum_eq_single 0]
  · simp [hu, sq]
  · intro j _ hj
    rw [coeff_eq_zero_of_natDegree_lt (p := h) (n := h.natDegree+j) (by omega), mul_zero]
  · simp

theorem natDegree_U {u : ℕ → ℝ} (hu : u 0 = 1) (h : P) :
    (U u h).natDegree = h.natDegree := by
  have hle : (U u h).natDegree ≤ h.natDegree := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [U, coeff_series, ite_eq_right (not_le.mpr hk)]
  by_cases hz : h = 0
  · subst h
    exact Nat.le_antisymm hle (by simp)
  · apply natDegree_eq_of_le_of_coeff_ne_zero hle
    rw [coeff_U_top hu]
    exact pow_ne_zero _ (leadingCoeff_ne_zero.mpr hz)

theorem Dw_self (w : ℕ → ℝ) (f : P) : Dw w f f = 0 := by
  ext k
  simp [Dw, coeff_series, mul_comm]

theorem Dw_add (w : ℕ → ℝ) (f g h : P) :
    Dw w f (g+h) = Dw w f g + Dw w f h := by
  ext k
  simp only [Dw, coeff_series, coeff_add]
  split
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp

theorem Dw_C_mul (w : ℕ → ℝ) (f g : P) (r : ℝ) :
    Dw w f (C r * g) = C r * Dw w f g := by
  ext k
  simp only [Dw, coeff_series, coeff_C_mul]
  split
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp

theorem Dw_sum {ι : Type*} (w : ℕ → ℝ) (f : P) (s : Finset ι) (g : ι → P) :
    Dw w f (∑ i ∈ s, g i) = ∑ i ∈ s, Dw w f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext k
    simp [Dw, coeff_series]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Dw_add, ih]

theorem Dw_decomposition {ι : Type*} (w : ℕ → ℝ) (f g : P) (s : Finset ι)
    (a r : ι → ℝ) (h : ι → P) (c : ℝ)
    (hf : ∀ i ∈ s, f = (X + C (a i)) * h i)
    (hg : g = C c * f + ∑ i ∈ s, C (r i) * h i) :
    Dw w f g = ∑ i ∈ s, C (r i) * U (delta w) (h i) := by
  rw [hg, Dw_add, Dw_C_mul, Dw_self, mul_zero, zero_add, Dw_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Dw_C_mul, hf i hi, Dw_delete]

private theorem good_nonzero {h : P} (hh : Good h) : h ≠ 0 := by
  intro he
  have hc := hh.1 0 (Nat.zero_le _)
  simp [he] at hc

theorem Good.X_add_C_mul {h : P} (hh : Good h) {a : ℝ} (ha : 0 < a) :
    Good ((X + C a) * h) := by
  constructor
  · intro k hk
    rw [natDegree_mul (X_add_C_ne_zero a) (good_nonzero hh), natDegree_X_add_C] at hk
    rw [add_mul, coeff_add, coeff_C_mul]
    cases k with
    | zero =>
      rw [coeff_X_mul_zero, zero_add]
      exact mul_pos ha (hh.1 0 (Nat.zero_le _))
    | succ k =>
      rw [coeff_X_mul]
      apply add_pos_of_pos_of_nonneg (hh.1 k (by omega))
      apply mul_nonneg ha.le
      by_cases hk' : k+1 ≤ h.natDegree
      · exact (hh.1 _ hk').le
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hk')]
  · intro z hz
    rw [val, eval₂_mul, eval₂_add, eval₂_X, eval₂_C] at hz
    rcases mul_eq_zero.mp hz with he | he
    · rw [eq_neg_of_add_eq_zero_left he]
      simp [ha]
    · exact hh.2 z he

theorem Negative.pencil_delete {h : P} (hh : Negative h) (a : ℝ) :
    Pencil ((X + C a) * h) h := by
  intro x y hx hy
  rw [val, eval₂_mul, eval₂_add, eval₂_X, eval₂_C, val, ← add_mul]
  apply mul_ne_zero _ (fun he => hx.ne' (hh x he).1)
  intro he
  have h₀ := congrArg Complex.im he
  simp at h₀
  exact (add_pos hx hy).ne h₀.symm

theorem not_propTo_delete {h : P} (hh : h ≠ 0) (a : ℝ) :
    ¬ PropTo ((X + C a) * h) h := by
  rintro ⟨r, hr⟩
  have hne : r ≠ 0 := by
    rintro rfl
    simp [hh] at hr
  have hd := congrArg natDegree hr
  rw [natDegree_C_mul hne, natDegree_mul (X_add_C_ne_zero a) hh, natDegree_X_add_C] at hd
  omega

theorem Pairs.singles {w : ℕ → ℝ} (hw : Pairs w) : Singles (delta w) := by
  intro h hh
  rw [← Dw_delete w 1 h]
  exact hw _ _ (hh.X_add_C_mul one_pos) hh (hh.2.pencil_delete 1)
    (not_propTo_delete (good_nonzero hh) 1)

theorem good_binomial (n : ℕ) : Good ((1+X)^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    constructor
    · intro k hk
      simp only [natDegree_one, Nat.le_zero] at hk
      simp [hk]
    · intro z hz
      simp [val] at hz
  | succ n ih =>
    rw [pow_succ', add_comm (1 : P) X]
    simpa only [map_one, add_comm (1 : P) X] using ih.X_add_C_mul one_pos

theorem Singles.tests {u : ℕ → ℝ} (hu : Singles u) : Tests u :=
  fun n => (hu _ (good_binomial n)).2

theorem Dw_single (f g : P) : Dw (fun j => if j = 0 then 1 else 0) f g = D f g := by
  ext k
  simp [Dw, D, coeff_series]

theorem U_X_mul (u : ℕ → ℝ) (h : P) : U u (X * h) = X * U u h := by
  ext k
  cases k with
  | zero => simp [coeff_U]
  | succ k =>
    rw [coeff_X_mul, coeff_U, coeff_U, Finset.sum_range_succ]
    simp only [Nat.sub_self, coeff_X_mul_zero, mul_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [show k.succ-j = k-j+1 by omega, show k.succ+j = k+j+1 by omega,
      coeff_X_mul, coeff_X_mul]

theorem U_X_pow_mul (u : ℕ → ℝ) (h : P) (n : ℕ) :
    U u (X ^ n * h) = X ^ n * U u h := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, U_X_mul, ih, mul_assoc]

theorem U_C_mul (u : ℕ → ℝ) (h : P) (a : ℝ) :
    U u (C a * h) = C (a^2) * U u h := by
  ext k
  rw [coeff_C_mul, coeff_U, coeff_U, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_C_mul, coeff_C_mul]
  ring

end Fisk
