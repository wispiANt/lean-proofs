module

public import MCycles.Six.FiveAux
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Int.ModEq

@[expose] public section

/-!
# Congruences modulo 4

For a tournament of order `n ≡ 1 mod 4` all row sums are even, and `M i j + 1 ≡ 2 mod 4` whenever i ≠ j and
`s i ≡ s j mod 4`. So `(M i j + 1)² ≥ 4` for these pairs.
-/

namespace SixGap
open Finset Matrix
open scoped Classical

variable {V : Type*} [Fintype V]

/-- The sign matrix with integer entries. -/
noncomputable def sgnZ (T : Tournament V) (i j : V) : ℤ :=
  if T.arc i j then 1 else if T.arc j i then -1 else 0

omit [Fintype V] in
theorem sgn_cast (T : Tournament V) (i j : V) : sgn T i j = (sgnZ T i j : ℚ) := by
  simp only [sgn, sgnZ]; split_ifs <;> simp

omit [Fintype V] in
theorem sgnZ_diag (T : Tournament V) (i : V) : sgnZ T i i = 0 := by simp [sgnZ, T.irrefl]

theorem sgnZ_skew (T : Tournament V) (i j : V) : sgnZ T j i = -sgnZ T i j := by
  have := (sgn_isSkew T).skew i j
  rw [sgn_cast, sgn_cast] at this; exact_mod_cast this

theorem sgnZ_cases (T : Tournament V) {i j : V} (h : i ≠ j) : sgnZ T i j = 1 ∨ sgnZ T i j = -1 := by
  have := (sgn_isSkew T).sq i j h
  rw [sgn_cast] at this
  have : sgnZ T i j * sgnZ T i j = 1 := by exact_mod_cast this
  exact mul_self_eq_one_iff.mp this

/-- Integer row sums. -/
noncomputable def rsZ (T : Tournament V) (i : V) : ℤ := ∑ j, sgnZ T i j
/-- The entries of `M` as integers. -/
noncomputable def mZ (T : Tournament V) (i j : V) : ℤ := ∑ k, sgnZ T i k * sgnZ T j k

theorem rs_cast (T : Tournament V) (i : V) : rs (sgn T) i = (rsZ T i : ℚ) := by
  simp [rs, rsZ, sgn_cast]
theorem mM_cast (T : Tournament V) (i j : V) : mM (sgn T) i j = (mZ T i j : ℚ) := by
  rw [(sgn_isSkew T).M_eq]; simp [mZ, sgn_cast]

theorem rsZ_parity (T : Tournament V) (i : V) : (2 : ℤ) ∣ rsZ T i - (Fintype.card V - 1) := by
  have e : rsZ T i - (Fintype.card V - 1) =
      ∑ k, (sgnZ T i k - (1 - if i = k then 1 else 0)) := by
    simp [rsZ, sum_sub_distrib]
  rw [e]
  refine dvd_sum fun k _ => ?_
  by_cases h : i = k
  · subst h; simp [sgnZ_diag]
  · rcases sgnZ_cases T h with a | a <;> simp [a, h]

theorem mZ_mod (T : Tournament V) {i j : V} (h : i ≠ j) :
    (4 : ℤ) ∣ mZ T i j - (rsZ T i + rsZ T j - Fintype.card V + 2) := by
  have e : mZ T i j - (rsZ T i + rsZ T j - Fintype.card V + 2) =
      ∑ k, (sgnZ T i k * sgnZ T j k - (sgnZ T i k + sgnZ T j k - 1)
        - (if k = i then 1 - sgnZ T j i else 0) - (if k = j then 1 - sgnZ T i j else 0)) := by
    simp only [mZ, rsZ, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const,
      card_univ, nsmul_eq_mul, mul_one]
    rw [sgnZ_skew T i j]; ring
  rw [e]
  refine dvd_sum fun k _ => ?_
  by_cases h1 : k = i
  · subst h1; simp [h, sgnZ_diag]
  by_cases h2 : k = j
  · subst h2; simp [Ne.symm h, sgnZ_diag]
  · rcases sgnZ_cases T (Ne.symm h1) with a | a <;> rcases sgnZ_cases T (Ne.symm h2) with b | b <;>
      simp [a, b, h1, h2]

theorem sg_int (T : Tournament V) : ∃ z : ℤ, sg (sgn T) = z :=
  ⟨∑ i, rsZ T i ^ 2, by simp [sg, rs_cast]⟩

section
variable (T : Tournament V) (hn : Fintype.card V % 4 = 1)
include hn

theorem rsZ_even (i : V) : (2 : ℤ) ∣ rsZ T i := by
  have := rsZ_parity T i; omega

/-- The indicator of the vertices with row sum `2` modulo `4`. -/
noncomputable def odd2 (T : Tournament V) (i : V) : ℚ := if (4 : ℤ) ∣ rsZ T i then 0 else 1

theorem entry_ge {i j : V} (h : i ≠ j) :
    4 * (1 - (odd2 T i - odd2 T j) ^ 2) ≤ (mM (sgn T) i j + 1) ^ 2 := by
  have a := rsZ_even T hn i; have b := rsZ_even T hn j; have c := mZ_mod T h
  have key : ((4 : ℤ) ∣ rsZ T i ↔ (4 : ℤ) ∣ rsZ T j) → 4 ≤ (mM (sgn T) i j + 1) ^ 2 := by
    intro g
    have d : (4 : ℤ) ∣ mZ T i j + 1 - 2 := by
      by_cases p : (4 : ℤ) ∣ rsZ T i
      · have q := g.mp p; omega
      · have q := fun x => p (g.mpr x); omega
    rw [mM_cast]
    have : (4 : ℤ) ≤ (mZ T i j + 1) ^ 2 := by
      have : mZ T i j + 1 ≤ -2 ∨ 2 ≤ mZ T i j + 1 := by omega
      rcases this with x | x <;> nlinarith
    exact_mod_cast this
  have nn := sq_nonneg (mM (sgn T) i j + 1)
  unfold odd2
  split_ifs with p q q
  · have := key (by tauto); linarith
  · linarith
  · linarith
  · have := key (by tauto); linarith

theorem rs_sq_ge (i : V) : 4 * odd2 T i ≤ rs (sgn T) i ^ 2 := by
  have a := rsZ_even T hn i
  unfold odd2
  split_ifs with p
  · have := sq_nonneg (rs (sgn T) i); linarith
  · rw [rs_cast]
    have : (4 : ℤ) ≤ rsZ T i ^ 2 := by
      have : rsZ T i ≤ -2 ∨ 2 ≤ rsZ T i := by omega
      rcases this with x | x <;> nlinarith
    have : (4 : ℚ) ≤ (rsZ T i : ℚ) ^ 2 := by exact_mod_cast this
    linarith

/-- An even row sum satisfies `2 |s| ≤ s²`. -/
theorem abs_rs_le (i : V) : 2 * |rs (sgn T) i| ≤ rs (sgn T) i ^ 2 := by
  have a := rsZ_even T hn i
  rw [rs_cast]
  have : 2 * |rsZ T i| ≤ rsZ T i ^ 2 := by
    obtain ⟨k, hk⟩ := a
    rw [hk, abs_mul, ← sq_abs, abs_mul]
    have : |k| = 0 ∨ 1 ≤ |k| := by have := abs_nonneg k; omega
    norm_num
    rcases this with x | x
    · rw [x]; norm_num
    · nlinarith
  exact_mod_cast this

end
end SixGap
