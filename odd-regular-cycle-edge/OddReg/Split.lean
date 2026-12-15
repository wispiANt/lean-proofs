module

public import Mathlib

@[expose] public section

/-!
# Split a regular multiplicity table into permutations

`OddReg.splitRegular`: a `V × V` table of naturals whose rows and columns all sum to `k`
is the sum of `k` permutation matrices. Proof: Hall on the positive entries gives a
permutation supported on them (`exists_perm_pos`); subtracting it drops every margin by
exactly one (`peel_margins`); induct on `k`.
-/

namespace OddReg

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Hall step: for `k > 0`, a `k`-regular table has a permutation supported by positive entries. -/
theorem exists_perm_pos {k : ℕ} (hk : 0 < k) (A : V → V → ℕ)
    (hrow : ∀ x, ∑ y, A x y = k) (hcol : ∀ y, ∑ x, A x y = k) :
    ∃ p : Equiv.Perm V, ∀ x, 0 < A x (p x) := by
  obtain ⟨f, hf, hpos⟩ :=
    (Fintype.all_card_le_filter_rel_iff_exists_injective (fun x y => 0 < A x y)).mp (by
      intro S
      apply Nat.le_of_mul_le_mul_left _ hk
      calc k * S.card = ∑ x ∈ S, ∑ y, A x y := by
            rw [sum_congr rfl fun x _ => hrow x, sum_const, smul_eq_mul, Nat.mul_comm]
        _ = ∑ x ∈ S, ∑ y ∈ univ.filter (fun y => ∃ a ∈ S, 0 < A a y), A x y := by
            refine sum_congr rfl fun x hx => (sum_subset (filter_subset _ _) ?_).symm
            intro y _ hy
            simp only [mem_filter, mem_univ, true_and, not_exists, not_and, not_lt] at hy
            exact Nat.le_zero.mp (hy x hx)
        _ = ∑ y ∈ univ.filter (fun y => ∃ a ∈ S, 0 < A a y), ∑ x ∈ S, A x y := sum_comm
        _ ≤ ∑ y ∈ univ.filter (fun y => ∃ a ∈ S, 0 < A a y), ∑ x, A x y :=
            sum_le_sum fun y _ => sum_le_sum_of_subset (subset_univ S)
        _ = k * (univ.filter (fun y => ∃ a ∈ S, 0 < A a y)).card := by
            rw [sum_congr rfl fun y _ => hcol y, sum_const, smul_eq_mul, Nat.mul_comm])
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), hpos⟩

/-- The table with one copy of the permutation `p` removed. -/
def peel (A : V → V → ℕ) (p : Equiv.Perm V) : V → V → ℕ :=
  fun x y => A x y - if p x = y then 1 else 0

omit [Fintype V] in
theorem peel_add (A : V → V → ℕ) (p : Equiv.Perm V) (hp : ∀ x, 0 < A x (p x)) (x y : V) :
    A x y = peel A p x y + if p x = y then 1 else 0 := by
  unfold peel
  split_ifs with h
  · subst h
    have := hp x
    omega
  · simp

/-- Column count of a permutation: each column is hit exactly once (unique preimage). -/
theorem sum_perm_col (p : Equiv.Perm V) (y : V) :
    ∑ x, (if p x = y then 1 else 0 : ℕ) = 1 := by
  simp only [← Equiv.eq_symm_apply, sum_ite_eq', mem_univ, ite_true]

theorem sum_perm_row (p : Equiv.Perm V) (x : V) :
    ∑ y, (if p x = y then 1 else 0 : ℕ) = 1 := by
  simp only [sum_ite_eq, mem_univ, ite_true]

/-- Subtraction: removing a supported permutation drops both margins exactly once. -/
theorem peel_margins {m : ℕ} (A : V → V → ℕ) (p : Equiv.Perm V) (hp : ∀ x, 0 < A x (p x))
    (hrow : ∀ x, ∑ y, A x y = m + 1) (hcol : ∀ y, ∑ x, A x y = m + 1) :
    (∀ x, ∑ y, peel A p x y = m) ∧ (∀ y, ∑ x, peel A p x y = m) := by
  constructor
  · intro x
    have e : ∑ y, A x y = ∑ y, (peel A p x y + if p x = y then 1 else 0) :=
      sum_congr rfl fun y _ => peel_add A p hp x y
    rw [sum_add_distrib, sum_perm_row, hrow x] at e
    omega
  · intro y
    have e : ∑ x, A x y = ∑ x, (peel A p x y + if p x = y then 1 else 0) :=
      sum_congr rfl fun x _ => peel_add A p hp x y
    rw [sum_add_distrib, sum_perm_col, hcol y] at e
    omega

/-- A table whose rows and columns all sum to `k` is a sum of `k` permutation matrices. -/
theorem splitRegular (k : ℕ) (A : V → V → ℕ)
    (hrow : ∀ x, ∑ y, A x y = k) (hcol : ∀ y, ∑ x, A x y = k) :
    ∃ p : Fin k → Equiv.Perm V, ∀ x y, A x y = ∑ i : Fin k, if p i x = y then 1 else 0 := by
  induction k generalizing A with
  | zero =>
    refine ⟨Fin.elim0, fun x y => ?_⟩
    rw [Fin.sum_univ_zero]
    exact (sum_eq_zero_iff.mp (hrow x)) y (mem_univ y)
  | succ m ih =>
    obtain ⟨p0, hp0⟩ := exists_perm_pos (Nat.succ_pos m) A hrow hcol
    obtain ⟨hr, hc⟩ := peel_margins A p0 hp0 hrow hcol
    obtain ⟨q, hq⟩ := ih (peel A p0) hr hc
    refine ⟨Fin.cons p0 q, fun x y => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [peel_add A p0 hp0 x y, hq x y]
    exact Nat.add_comm _ _

end OddReg
