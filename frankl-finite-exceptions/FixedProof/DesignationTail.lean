module

public import Joined.LastTools.Defs
public import Joined.LastTools.Esymm
public import Joined.LastTools.Slice
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic
public import FixedProof.Last.Proj
public import FixedProof.Last.RowSplit
public import FixedProof.ModifiedTest
public import Joined.LastTools.Moments

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last

/-- An exponential tail for the repeated score minus the hole score under
uniform designations. The two populations have independent orders. -/
theorem designation_score_tail {n m : ℕ} {A B : Finset (Fin n)}
    {c : Fin n → ℝ} (hc : Centred m c) (hA : A ⊆ inside n m) (hB : B ⊆ (inside n m)ᶜ)
    {C Q : ℝ} (coord : ∀ x, |c x| ≤ C)
    (variance : ((A.card : ℝ) / (inside n m).card * ∑ x ∈ inside n m, c x ^ 2) +
      ((B.card : ℝ) / (inside n m)ᶜ.card * ∑ x ∈ (inside n m)ᶜ, c x ^ 2) ≤ Q)
    (D : ℝ) :
    avg n m (fun σ => if D < lin c (σ • B) - lin c (σ • A) then 1 else 0) ≤
      Real.exp (-D + Q * Real.exp C) := by
  classical
  let I := inside n m
  let O := (inside n m)ᶜ
  let vA := (A.card : ℝ) / I.card * ∑ x ∈ I, c x ^ 2
  let vB := (B.card : ℝ) / O.card * ∑ x ∈ O, c x ^ 2
  let EA := LastTools.smean I A.card (fun X => Real.exp (-lin c X))
  let EB := LastTools.smean O B.card (fun Y => Real.exp (lin c Y))
  have hEA : EA ≤ Real.exp (vA * Real.exp C) := by
    simpa only [EA, vA, I, lin, neg_one_mul, abs_neg, abs_one, one_mul, one_pow, neg_sq] using
      LastTools.smean_exp_linear (card_le_card hA) hc.1 (fun x _ => coord x) (-1)
  have hEB : EB ≤ Real.exp (vB * Real.exp C) := by
    simpa only [EB, vB, lin, abs_one, one_mul, one_pow] using
      LastTools.smean_exp_linear (card_le_card hB) hc.2 (fun x _ => coord x) 1
  have EB0 : 0 ≤ EB := expect_nonneg fun _ _ => (Real.exp_pos _).le
  have E : avg n m (fun σ => Real.exp (-lin c (σ • A)) * Real.exp (lin c (σ • B))) = EA * EB := by
    rw [avg_pair rfl rfl hA hB (fun X Y => Real.exp (-lin c X) * Real.exp (lin c Y))]
    simp only [← mul_expect]
    change (𝔼 X ∈ I.powersetCard A.card, Real.exp (-lin c X) * EB) = EA * EB
    rw [← expect_mul]
    rfl
  calc
    _ ≤ avg n m (fun σ => Real.exp (-D) *
        (Real.exp (-lin c (σ • A)) * Real.exp (lin c (σ • B)))) := by
      apply avg_mono
      intro σ _
      rw [← Real.exp_add, ← Real.exp_add]
      split_ifs with h
      · apply Real.one_le_exp
        linarith only [h]
      · positivity
    _ = Real.exp (-D) * (EA * EB) := by rw [avg_mul, E]
    _ ≤ Real.exp (-D) * (Real.exp (vA * Real.exp C) * Real.exp (vB * Real.exp C)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hEA hEB EB0 (Real.exp_pos _).le) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [← add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right variance (Real.exp_pos _).le) _

/-- The uniform designation exception in Lemma 62(a), under the finite
variance budget for the two sampled populations. -/
theorem uniform_clipped_exception {n m d K L r t : ℕ} {D C Q : ℝ}
    {c : Fin n → ℝ} {F : Finset (Finset (Fin n))} (hr : 3 ≤ r) (ht : 1 ≤ t)
    (hD : 0 ≤ D) (hs : Shifted F) (hf : Feasible r t F)
    (hc : Centred m c) (coord : ∀ x, |c x| ≤ C)
    (cross : ∀ i j : Fin n, i.val < m → m ≤ j.val → c i - c j ≤ 1)
    {rep : Finset ℕ} (hrep : rep ⊆ range r) (hrep2 : rep.card = 2)
    {A B : Finset (Fin n)} (hA : A ⊆ inside n m) (hB : B ⊆ (inside n m)ᶜ)
    (hcard : A.card = t - 1)
    (variance : ((A.card : ℝ) / (inside n m).card * ∑ x ∈ inside n m, c x ^ 2) +
      ((B.card : ℝ) / (inside n m)ᶜ.card * ∑ x ∈ (inside n m)ᶜ, c x ^ 2) ≤ Q) :
    avg n m (fun σ => by classical
      exact if (Test.scoreClip r m d K L D c F hs cross).NoPartition r rep (σ • A) (σ • B)
        then 0 else 1) ≤ Real.exp (-(D / 2) + Q * Real.exp C) := by
  classical
  have hsum : ∑ x, c x = 0 := by
    rw [split_sides (m := m)]
    exact (congrArg₂ (· + ·) hc.1 hc.2).trans (add_zero 0)
  refine (avg_mono ?_).trans (designation_score_tail hc hA hB coord variance (D / 2))
  intro σ _
  by_cases good : lin c (σ • B) - lin c (σ • A) ≤ D / 2
  · have hc' : (σ • A).card = t - 1 := (card_smul' _ _).trans hcard
    have disj : Disjoint (σ • A) (σ • B) := by
      apply disjoint_left.mpr
      intro x hx hy
      exact (mem_compl.mp (hB (mem_smul_iff.mp hy))) (hA (mem_smul_iff.mp hx))
    rw [ite_eq_left (clipped_no_partition hr ht hD hs hf hsum cross hrep hrep2 hc' disj good),
      ite_eq_right (not_lt_of_ge good)]
  · rw [ite_eq_left (lt_of_not_ge good)]
    split_ifs <;> norm_num

end Last
