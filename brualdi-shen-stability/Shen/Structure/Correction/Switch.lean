module

public import Shen.Skew
public import Shen.Structure.Circulation.Squares
import Mathlib.Tactic.Ring

@[expose] public section
namespace BrualdiShen
open Finset Equiv

variable {r c : ℕ} {A : Board r c}

namespace Matching
variable (P : Matching A)

/-- Exchange the mates of two rows with equal sign in one column. Defined
by conjugation, so no sign hypothesis is needed for the involution. -/
def switch (x : Fin c) (i k : Fin r) (h : A i x = A k x) (_hne : i ≠ k) : Matching A where
  mate y v := if y = x then swap i k (P.mate x (swap i k v)) else P.mate y v
  inv y v := by
    by_cases hy : y = x
    · simp only [hy,↓reduceIte,swap_apply_self]
      rw [P.inv x,swap_apply_self]
    · simp only [hy,↓reduceIte]
      exact P.inv y v
  flip y v := by
    by_cases hy : y = x
    · subst hy
      have hs (u) : A (swap i k u) y = A u y := by
        by_cases a : u = i
        · rw [a,swap_apply_left,h]
        by_cases b : u = k
        · rw [b,swap_apply_right,h]
        rw [swap_apply_of_ne_of_ne a b]
      simp only [↓reduceIte]
      rw [hs,P.flip,hs]
    · simp only [hy,↓reduceIte]
      exact P.flip y v

variable {x : Fin c} {i k : Fin r} (h : A i x = A k x) (hne : i ≠ k)

theorem switch_other {y : Fin c} (hy : y ≠ x) : (P.switch x i k h hne).mate y = P.mate y := by
  funext v
  simp [switch,hy]

theorem mate_ne {x : Fin c} {i k : Fin r} (hs : IsSign (A i x)) (h : A i x = A k x) :
    P.mate x i ≠ k := by
  intro e
  have := P.flip x i
  rw [e,← h] at this
  exact hs.ne_neg this

theorem switch_left (hs : IsSign (A i x)) :
    (P.switch x i k h hne).mate x i = P.mate x k := by
  simp only [switch,↓reduceIte,swap_apply_left]
  exact swap_apply_of_ne_of_ne (P.mate_ne (h ▸ hs) h.symm) (P.mate_ne (h ▸ hs) rfl)

theorem switch_right (hs : IsSign (A i x)) :
    (P.switch x i k h hne).mate x k = P.mate x i := by
  simp only [switch,↓reduceIte,swap_apply_right]
  exact swap_apply_of_ne_of_ne (P.mate_ne hs rfl) (P.mate_ne hs h)

theorem switch_fixed {v : Fin r} (h1 : v ≠ i) (h2 : v ≠ k) (h3 : v ≠ P.mate x i)
    (h4 : v ≠ P.mate x k) : (P.switch x i k h hne).mate x v = P.mate x v := by
  simp only [switch,↓reduceIte,swap_apply_of_ne_of_ne h1 h2]
  exact swap_apply_of_ne_of_ne (fun e => h3 ((P.reverse x v i).mp e).symm)
    (fun e => h4 ((P.reverse x v k).mp e).symm)

open Circulation in
theorem switch_weight (hs : IsSign (A i x)) (p q : Fin r) :
    (P.switch x i k h hne).weight p q x = P.weight p q x + A i x *
      (edge i (P.mate x k) p q + edge k (P.mate x i) p q -
        edge i (P.mate x i) p q - edge k (P.mate x k) p q) := by
  have hl := P.switch_left h hne hs
  have hr := P.switch_right h hne hs
  have hl' := ((P.switch x i k h hne).reverse x _ _).mp hl
  have hr' := ((P.switch x i k h hne).reverse x _ _).mp hr
  have fi := P.flip x i
  have fk := P.flip x k
  rw [← h] at fk
  have n1 := P.mate_ne hs (k := i) rfl
  have n2 := P.mate_ne hs h
  have n3 := P.mate_ne (h ▸ hs) h.symm
  have n4 := P.mate_ne (h ▸ hs : IsSign (A k x)) (k := k) rfl
  have n5 : P.mate x i ≠ P.mate x k := fun e => hne ((P.inv x).injective e)
  have ii := P.inv x i
  have kk := P.inv x k
  set a := P.mate x i with ha
  set b := P.mate x k with hb
  unfold weight edge
  by_cases p1 : p = i
  · subst p1
    rw [hl,← ha]
    simp only [hne,n1.symm,n3.symm,true_and,false_and,↓reduceIte,sub_zero,zero_sub,add_zero,
      zero_add,eq_comm (b := q)]
    split_ifs <;> ring
  by_cases p2 : p = k
  · subst p2
    rw [hr,← hb,← h]
    simp only [hne.symm,n2.symm,n4.symm,true_and,false_and,↓reduceIte,sub_zero,zero_sub,add_zero,
      zero_add,eq_comm (b := q)]
    split_ifs <;> ring
  by_cases p3 : p = a
  · subst p3
    rw [hr',ii,fi]
    simp only [n1,n2,n5,true_and,false_and,↓reduceIte,sub_zero,zero_sub,add_zero,
      zero_add,eq_comm (b := q)]
    split_ifs <;> ring
  by_cases p4 : p = b
  · subst p4
    rw [hl',kk,fk]
    simp only [n3,n4,n5.symm,true_and,false_and,↓reduceIte,sub_zero,zero_sub,add_zero,
      zero_add,eq_comm (b := q)]
    split_ifs <;> ring
  rw [P.switch_fixed h hne p1 p2 p3 p4]
  simp only [p1,p2,p3,p4,false_and,↓reduceIte,sub_self,add_zero,mul_zero]

open Circulation in
theorem switch_skew (hs : IsSign (A i x)) (p q : Fin r) :
    (P.switch x i k h hne).skew p q = P.skew p q + A i x *
      (edge i (P.mate x k) p q + edge k (P.mate x i) p q -
        edge i (P.mate x i) p q - edge k (P.mate x k) p q) := by
  unfold skew
  rw [← add_sum_erase _ _ (mem_univ x),← add_sum_erase univ (P.weight p q) (mem_univ x),
    P.switch_weight h hne hs]
  have e : ∑ y ∈ univ.erase x, (P.switch x i k h hne).weight p q y =
      ∑ y ∈ univ.erase x, P.weight p q y := by
    refine sum_congr rfl fun y hy => ?_
    unfold weight
    rw [P.switch_other h hne (ne_of_mem_erase hy)]
  rw [e]
  ring

end Matching
end BrualdiShen
