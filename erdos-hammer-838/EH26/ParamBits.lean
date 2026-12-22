module

public import EH26.ParamMartingale
public import EH26.ParamPairs

/-! Cauchy–Schwarz across all bit positions, observations and rows. -/

@[expose] public section
namespace EH26.Param
open Erdos838.Core EH25.Geo
open Laws (selections size)

theorem sum_square {X : Type} (xs : List X) (f : X → Rat) :
    (total xs f)^2 ≤ (xs.length:Rat)*total xs (fun x => (f x)^2) := by
  have a := total_nonneg xs (fun x => total xs (fun y => f x*f x+f y*f y-2*(f x*f y)))
    (fun x _ => total_nonneg _ _ (fun y _ => by have := sq_nn (f x-f y); grind))
  simp only [total_sub,total_add,total_const,total_mul,total_right] at a
  simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
  grind

structure Bits {X : Type} (xs : List X) where
  count : Nat
  T : Nat
  h : Nat → X → Nat
  f : Nat → X → Rat
  refines : ∀ i < T, ∀ x ∈ xs, ∀ y ∈ xs, h (i+1) x = h (i+1) y → h i x = h i y
  bit : ∀ j < count, ∀ x ∈ xs, f j x = 0 ∨ f j x = 1
  fromBand : Nat → X → Nat
  toBand : Nat → X → Nat

namespace Bits
variable {X : Type} {xs : List X} (l : Bits xs)

def rows := grid (List.range l.count) (grid (List.range l.T) xs Prod.mk) Prod.mk
def movement (u : Nat × Nat × X) := change xs l.h (l.f u.1) u.2.1 u.2.2
def first (u : Nat × Nat × X) := l.fromBand u.1 u.2.2
def last (u : Nat × Nat × X) := l.toBand u.2.1 u.2.2

theorem energy : (total l.rows l.movement)^2 ≤
    (xs.length:Rat)^2 * l.count^2 * l.T := by
  have a := sum_square l.rows l.movement
  have t : total l.rows (fun u => (l.movement u)^2) ≤ (l.count:Rat)*xs.length := by
    rw [rows,grid_sum]
    have b := total_mono_bound (List.range l.count)
      (fun j => total (grid (List.range l.T) xs Prod.mk) (fun w => (l.movement (j,w))^2))
      (xs.length:Rat) (fun j hj => by
        rw [grid_sum]
        exact variation_energy xs l.h (l.f j) l.T l.refines (l.bit j (List.mem_range.mp hj)))
    rwa [List.length_range] at b
  apply Rat.le_trans a
  have h := Rat.mul_le_mul_of_nonneg_left t (Rat.natCast_nonneg (a:=l.rows.length))
  apply Rat.le_trans h
  rw [rows,grid_len,grid_len,List.length_range,List.length_range,
    Rat.natCast_mul,Rat.natCast_mul]
  simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
  grind

def both (q i j : Nat) (a : List Nat) :=
  decide (i < q ∧ j < q ∧ i ≠ j) && hit i j a

def selected (q : Nat) (a : List Nat) :=
  total l.rows fun u => if both q (l.first u) (l.last u) a then l.movement u else 0

theorem joint {q H : Nat} (h : H ≤ q) :
    (q:Rat)^2 * total (selections q H) (l.selected q) ≤
      (Laws.size q H:Rat)*H^2 * total l.rows l.movement := by
  unfold selected
  rw [total_swap,← total_mul,← total_mul]
  apply total_le
  intro x _
  have p : 0 ≤ l.movement x := change_nn ..
  by_cases u : l.first x < q ∧ l.last x < q ∧ l.first x ≠ l.last x
  · have v := Rat.natCast_le_natCast.mpr (hits_bound u.1 u.2.1 u.2.2 h)
    simp only [Rat.natCast_mul,Rat.natCast_pow] at v
    have b := Rat.mul_le_mul_of_nonneg_right v p
    have a := congrArg (fun y => y*l.movement x) (indicator (selections q H)
      (hit (l.first x) (l.last x)))
    rw [← total_right] at a
    have f (b : Bool) : (if b then (1:Rat) else 0)*l.movement x =
        (if b then l.movement x else 0) := by cases b <;> simp
    simp only [f] at a
    simp only [both,decide_eq_true u,Bool.true_and]
    rw [a]
    unfold hits at b
    grind
  · simp only [both,u,decide_false,Bool.false_and,Bool.false_eq_true,if_false,total_const,
      Rat.mul_zero]
    exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg
      (Rat.pow_nonneg Rat.natCast_nonneg)) p

end Bits
end EH26.Param
