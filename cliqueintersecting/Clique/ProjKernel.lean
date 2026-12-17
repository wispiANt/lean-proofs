module
public import Clique.Pilot
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
@[expose] public section
noncomputable section
open Finset
namespace Clique.Proj
variable {E I : Type} [DecidableEq E] [Fintype E] [Fintype I] (C : I → Finset E)

def B := univ.biUnion fun i => (C i).powerset
def A := univ.biUnion fun i => (univ \ C i).powerset
def D (E : Type) [Fintype E] := (2 : ℝ)^Fintype.card E
omit [DecidableEq E] in
lemma pos : 0 < D E := by unfold D; positivity
omit [Fintype E] in
lemma memB (R : Finset E) : R ∈ B C ↔ small C R := by simp [B, small]
def K (S R : Finset E) := (∑ T ∈ A C, chi S T * chi R T) / D E
/-- Project the restriction to the union of the pattern cubes onto the frequencies in A. -/
def P (u : Finset E → ℝ) (S : Finset E) := ∑ R ∈ B C, K C S R * u R
def U : Submodule ℝ (Finset E → ℝ) where
  carrier := {u | ∀ i, ∑ R ∈ (C i).powerset, u R = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i
    simp only [Pi.add_apply, sum_add_distrib, hx i, hy i, add_zero]
  smul_mem' := by
    intro a x hx i
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hx i, mul_zero]

lemma wP (u : Finset E → ℝ) (T : Finset E) (ht : T ∈ A C) :
    walsh (P C u) T = ∑ R ∈ B C, u R * chi T R := by
  unfold walsh P
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun R _ => ?_
  unfold K
  simp only [sum_div, sum_mul]
  rw [sum_comm]
  have ho (X : Finset E) : (∑ S, chi X S * chi T S) = if X = T then D E else 0 := by
    simpa [D] using ortho univ X T
  calc
    _ = ∑ X ∈ A C, (∑ S, chi X S * chi T S) * (chi R X * u R / D E) := by
      refine sum_congr rfl fun X _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun S _ => ?_
      rw [chi_comm S X]; ring
    _ = _ := by
      simp only [ho, ite_mul, zero_mul, sum_ite_eq', ite_eq_left ht]
      rw [chi_comm R T]
      have h : D E ≠ 0 := pos.ne'
      field_simp

lemma freq (u : Finset E → ℝ) (X : Finset E) :
    ∑ T ∈ (univ \ X).powerset, walsh u T =
      (2 : ℝ)^((univ \ X).card) * ∑ R ∈ X.powerset, u R := by
  unfold walsh
  rw [sum_comm]
  have h (R : Finset E) : (∑ T ∈ (univ \ X).powerset, chi T R) =
      if R ⊆ X then (2 : ℝ)^((univ \ X).card) else 0 := by
    simp_rw [fun T => chi_comm T R]
    simpa [show ∀ T : Finset E, chi ∅ T = 1 by simp [chi], sdiff_eq_empty_iff_subset]
      using fiber X R ∅
  simp_rw [← mul_sum, h]
  rw [← show univ.filter (fun R : Finset E => R ⊆ X) = X.powerset by ext; simp,
      sum_filter, mul_sum]
  exact sum_congr rfl fun R _ => by split <;> ring

def mask (u : Finset E → ℝ) (S : Finset E) := if S ∈ B C then u S else 0

lemma masked (u : Finset E → ℝ) (T : Finset E) (ht : T ∈ A C) :
    walsh (P C u) T = walsh (mask C u) T := by
  rw [wP C u T ht]
  simp [walsh, mask, ite_mul]

lemma pmem (u : Finset E → ℝ) (hu : u ∈ U C) : P C u ∈ U C := by
  intro i
  have h : (∑ T ∈ (univ \ C i).powerset, walsh (P C u) T) =
      ∑ T ∈ (univ \ C i).powerset, walsh (mask C u) T :=
    sum_congr rfl fun T ht => masked C u T (mem_biUnion.mpr ⟨i, mem_univ _, ht⟩)
  rw [freq, freq] at h
  refine (mul_left_cancel₀ (by positivity) h).trans (Eq.trans ?_ (hu i))
  exact sum_congr rfl fun R hr => ite_eq_left ((memB C R).mpr ⟨i, mem_powerset.mp hr⟩)

lemma fac (X : Finset E) :
    (2 : ℝ)^((univ \ X).card) * 2^X.card = D E := by
  rw [← pow_add, card_sdiff_add_card_eq_card (subset_univ X), card_univ]; rfl

omit [Fintype E] in
lemma absChi (R T : Finset E) : |chi R T| = 1 := by simp [chi, abs_pow]

end Clique.Proj
