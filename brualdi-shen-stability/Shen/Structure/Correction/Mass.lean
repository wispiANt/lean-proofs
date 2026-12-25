module

public import Shen.Skew
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace BrualdiShen.Crossing
open Finset
open scoped Classical
variable {r c : ℕ} {A : Board r c}

theorem even_symm (f : Fin r → Fin r → ℕ) (h : ∀ i j, f i j = f j i) (h0 : ∀ i, f i i = 0) :
    Even (∑ i, ∑ j, f i j) := by
  rw [← ZMod.natCast_eq_zero_iff_even,← Fintype.sum_prod_type',Nat.cast_sum]
  refine sum_involution (fun p _ => p.swap) ?_ ?_ (fun _ _ => mem_univ _) (fun p _ => p.swap_swap)
  · rintro ⟨i,j⟩ _
    simp only [Prod.swap_prod_mk]
    rw [h j i]
    exact CharTwo.add_self_eq_zero _
  · rintro ⟨i,j⟩ _ hn e
    have : j = i := congrArg Prod.fst e
    subst this
    simp [h0] at hn

/-- Occurrences of a positive row i matched to j. -/
def occ (P : Matching A) (i j : Fin r) : ℕ :=
  (univ.filter fun x => A i x = 1 ∧ P.mate x i = j).card

theorem skew_occ (hs : ∀ i x, IsSign (A i x)) (P : Matching A) (i j : Fin r) :
    P.skew i j = occ P i j - occ P j i := by
  unfold Matching.skew occ
  rw [card_filter,card_filter]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hf := P.flip x i
  unfold Matching.weight
  simp only [← P.reverse x i j]
  by_cases h : P.mate x i = j
  · rw [h] at hf
    rcases hs i x with a|a <;> simp [h,hf,a]
  · simp [h]

/-- The positive part of the skew has even mass. -/
theorem skew_even (hA : Balanced A) (hc : Even c) (P : Matching A) :
    Even (∑ i, ∑ j, (P.skew i j).toNat) := by
  have split (i j) : (P.skew i j).toNat + min (occ P i j) (occ P j i) = occ P i j := by
    rw [skew_occ hA.signs]; omega
  have total : ∑ i, ∑ j, occ P i j = ∑ x : Fin c, (univ.filter fun i => A i x = 1).card := by
    have row (i : Fin r) : ∑ j, occ P i j = (univ.filter fun x => A i x = 1).card := by
      rw [card_eq_sum_card_fiberwise (f := fun x => P.mate x i) (t := univ)
        (fun _ _ => mem_coe.mpr (mem_univ _))]
      refine sum_congr rfl fun j _ => ?_
      unfold occ
      rw [filter_filter]
    simp only [row,card_filter]
    exact sum_comm
  have half (x : Fin c) : 2 * (univ.filter fun i => A i x = 1).card = r := by
    have h : ∑ i, (A i x + 1) = r := by simp [sum_add_distrib,hA.cols x]
    have h' : ∑ i, (A i x + 1) = 2 * ((univ.filter fun i => A i x = 1).card : ℤ) := by
      rw [card_filter]
      push_cast
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rcases hA.signs i x with a|a <;> simp [a]
    omega
  have e1 : Even (∑ i, ∑ j, occ P i j) := by
    rw [total]
    have : ∀ x : Fin c, (univ.filter fun i => A i x = 1).card = r/2 := fun x => by
      have := half x; omega
    simp only [this,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact hc.mul_right _
  have e2 : Even (∑ i, ∑ j, min (occ P i j) (occ P j i)) := by
    refine even_symm _ (fun i j => min_comm _ _) fun i => ?_
    have : occ P i i = 0 := by
      refine card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_)
      rintro x _ ⟨a,b⟩
      have := P.flip x i
      rw [b,a] at this
      omega
    simp [this]
  have e3 : ∑ i, ∑ j, occ P i j = ∑ i, ∑ j, (P.skew i j).toNat +
      ∑ i, ∑ j, min (occ P i j) (occ P j i) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => (split i j).symm
  rw [e3] at e1
  exact (Nat.even_add.mp e1).mpr e2

end BrualdiShen.Crossing
