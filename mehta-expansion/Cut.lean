module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section

namespace Mehta
open Finset

variable {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)

/-- A bounded nonnegative test function can increase in aggregate on S only
through the outgoing cut. The inside contribution is bounded by column sums. -/
private theorem cut_test (nn : ∀ i j, 0 ≤ A i j) (cols : ∀ j, ∑ i, A i j = 1)
    (S : Finset (Fin n)) (y : Fin n → ℝ) (u : ℝ)
    (hy : ∀ i, 0 ≤ y i) (hu : ∀ i, y i ≤ u) :
    ∑ i ∈ S, ((∑ j, A i j * y j) - y i) ≤ (∑ i ∈ S, ∑ j ∈ Sᶜ, A i j) * u := by
  have inside : (∑ i ∈ S, ∑ j ∈ S, A i j * y j) ≤ ∑ j ∈ S, y j := by
    rw [sum_comm]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_mul]
    have h : ∑ i ∈ S, A i j ≤ 1 := calc
      _ ≤ ∑ i, A i j := sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => nn i j
      _ = 1 := cols j
    exact mul_le_of_le_one_left (hy j) h
  have outside : (∑ i ∈ S, ∑ j ∈ Sᶜ, A i j * y j) ≤ (∑ i ∈ S, ∑ j ∈ Sᶜ, A i j) * u := by
    simp only [sum_mul]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hu j) (nn i j)
  rw [sum_sub_distrib]
  have split (i : Fin n) := sum_add_sum_compl S (fun j => A i j * y j)
  simp_rw [← split, sum_add_distrib]
  linarith only [inside, outside]

/-- Each resolvent column achieves its maximum on the diagonal. At an
off-diagonal maximum the resolvent equation would force that maximum to
be nonpositive, contradicting the strictly positive column sum. -/
private theorem diag_max (nn : ∀ i j, 0 ≤ A i j) (rows : ∀ i, ∑ j, A i j = 1)
    (d : ℝ) (dp : 0 < d) (bcols : ∀ j, ∑ i, B i j = 1 / d)
    (eq : ∀ i j, (1+d)*B i j - ∑ k, A i k * B k j = if i = j then 1 else 0)
    (i j : Fin n) : B i j ≤ B j j := by
  obtain ⟨m, _, hm⟩ := exists_max_image univ (fun k => B k j) ⟨j, mem_univ j⟩
  by_cases mj : m = j
  · subst m
    exact hm i (mem_univ i)
  have h := eq m j
  rw [ite_eq_right mj] at h
  have he : ∑ k, A m k * B k j ≤ B m j := calc
    _ ≤ ∑ k, A m k * B m j :=
      sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hm k hk) (nn m k)
    _ = _ := by rw [← sum_mul, rows, one_mul]
  have hnonpos : B m j ≤ 0 := by
    by_contra! hp
    linarith only [he, h, mul_pos dp hp]
  have bad : ∑ k, B k j ≤ 0 := sum_nonpos fun k hk => (hm k hk).trans hnonpos
  rw [bcols] at bad
  exact ((one_div_pos.mpr dp).not_ge bad).elim

/-- The resolvent at 1 + g/(4n) yields expansion at least g/(4n)
when its trace above the stationary contribution is at most n/g. -/
theorem cut_lower (nn : ∀ i j, 0 ≤ A i j)
    (rows : ∀ i, ∑ j, A i j = 1) (cols : ∀ j, ∑ i, A i j = 1)
    (hn : 2 ≤ n) (g d : ℝ) (hg : 0 < g) (hd : d = g / (4*n))
    (left : ((1+d) • (1 : Matrix (Fin n) (Fin n) ℝ) - A) * B = 1)
    (right : B * ((1+d) • (1 : Matrix (Fin n) (Fin n) ℝ) - A) = 1)
    (tr : B.trace ≤ 1/d + n/g) (S : Finset (Fin n))
    (hs : 0 < S.card) (half : 2*S.card ≤ n) :
    g/(4*n) ≤ (∑ i ∈ S, ∑ j ∈ Sᶜ, A i j) / S.card := by
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have dp : 0 < d := by rw [hd]; positivity
  rw [sub_mul, Matrix.smul_mul, one_mul] at left
  rw [mul_sub, Matrix.mul_smul, mul_one] at right
  have eq (i j : Fin n) : (1+d)*B i j - ∑ k, A i k * B k j = if i = j then 1 else 0 := by
    simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.one_apply] using congrArg (fun M => M i j) left
  have eq' (i j : Fin n) : (1+d)*B i j - ∑ k, B i k * A k j = if i = j then 1 else 0 := by
    simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.one_apply] using congrArg (fun M => M i j) right
  have bcols (j : Fin n) : ∑ i, B i j = 1 / d := by
    have e := sum_congr (s₁ := univ) rfl (fun i _ => eq i j)
    rw [sum_sub_distrib, ← mul_sum, sum_comm] at e
    simp only [← sum_mul, cols, one_mul, sum_ite_eq', mem_univ, ite_true] at e
    apply (eq_div_iff dp.ne').mpr
    linarith only [e]
  have brows (i : Fin n) : ∑ j, B i j = 1 / d := by
    have e := sum_congr (s₁ := univ) rfl (fun j _ => eq' i j)
    rw [sum_sub_distrib, ← mul_sum, sum_comm] at e
    simp only [← mul_sum, rows, mul_one, sum_ite_eq, mem_univ, ite_true] at e
    apply (eq_div_iff dp.ne').mpr
    linarith only [e]
  let z (i : Fin n) := ∑ j ∈ S, B i j
  let t := ∑ j ∈ S, B j j
  let y (i : Fin n) := t - z i
  have dom (i : Fin n) (s : Finset (Fin n)) : ∑ j ∈ s, B i j ≤ ∑ j ∈ s, B j j :=
    sum_le_sum fun j _ => diag_max A B nn rows d dp bcols eq i j
  have yn (i : Fin n) : 0 ≤ y i := sub_nonneg.mpr (dom i S)
  have yu (i : Fin n) : y i ≤ n/g := by
    have e : z i + ∑ j ∈ Sᶜ, B i j = 1/d := (sum_add_sum_compl S _).trans (brows i)
    have f : t + ∑ j ∈ Sᶜ, B j j = B.trace := sum_add_sum_compl S (fun j => B j j)
    unfold y
    linarith only [tr, e, f, dom i Sᶜ]
  -- Average d*z is |S|/n, and d times the oscillation is at most 1/4.
  have avg : d * ∑ i, z i = S.card := by
    change d * (∑ i, ∑ j ∈ S, B i j) = (S.card : ℝ)
    rw [sum_comm (f := fun i j => B i j)]
    simp only [bcols, sum_const, nsmul_eq_mul]
    field_simp
  have dz (i : Fin n) : d * z i ≤ 3/4 := by
    have osc (j : Fin n) : d * z i - d * z j ≤ 1/4 := calc
      _ = d * (y j - y i) := by unfold y; ring
      _ ≤ d * (n/g) := mul_le_mul_of_nonneg_left (by linarith only [yn i, yu j]) dp.le
      _ = 1/4 := by rw [hd]; field_simp
    have e := sum_le_sum (s := univ) (fun j _ => osc j)
    rw [sum_sub_distrib, ← mul_sum univ z d, avg] at e
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at e
    have h : (2:ℝ) * S.card ≤ n := by exact_mod_cast half
    apply le_of_mul_le_mul_left _ np
    linarith only [e, h]
  have inc (i : Fin n) (hi : i ∈ S) : 1/4 ≤ (∑ j, A i j * y j) - y i := by
    have e := sum_congr (s₁ := S) rfl (fun j _ => eq i j)
    rw [sum_sub_distrib, ← mul_sum, sum_comm, sum_ite_eq, ite_eq_left hi] at e
    simp only [← mul_sum] at e
    change (1+d) * z i - ∑ k, A i k * z k = 1 at e
    simp only [y, mul_sub, sum_sub_distrib, ← sum_mul, rows, one_mul]
    linarith only [dz i, e]
  have h := (sum_le_sum inc).trans (cut_test A nn cols S y (n/g) yn yu)
  rw [sum_const, nsmul_eq_mul] at h
  have sp : 0 < (S.card : ℝ) := by exact_mod_cast hs
  field_simp at h ⊢
  linarith only [h]

end Mehta
