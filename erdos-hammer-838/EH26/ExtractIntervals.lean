module

public import EH26.ExtractRegister

/-! A downward schedule of (k−1)Z equal slots intersected with the
initial log mass interval. Work throughout in units of L. -/

@[expose] public section
namespace EH26.Extract
open Erdos838.Core EH25.Opt

def increment (f : Nat → Rat) (s : Nat) := f (s+1) - f s

theorem telescope (f : Nat → Rat) (s n : Nat) :
    total (List.range' s n) (increment f) = f (s+n) - f s := by
  induction n generalizing s with
  | zero => simp [total]; grind
  | succ n ih =>
    rw [List.range'_succ,total,ih,increment,Nat.add_right_comm s 1 n]
    grind

structure Intervals (k : Nat) where
  Z : Nat
  many : 0 < Z
  mass : Rat
  upper : mass ≤ 1
  lower : 1-2/(mBase k:Rat) ≤ mass

namespace Intervals
variable {k : Nat} (I : Intervals k)

def stop := (k-1)*I.Z
def start (j : Nat) := if j = 0 then 0 else I.stop-j*I.Z
def suffix (j : Nat) := List.range' (I.start j) (I.stop-I.start j)
def width := unit k / (I.Z:Rat)
def used (s : Nat) := max 0 (I.mass-1+(s:Rat)*I.width)

theorem le (j : Nat) : I.start j ≤ I.stop := by unfold start; split <;> omega

theorem sub (j : Nat) : (I.suffix j).Sublist (List.range I.stop) := by
  have e : List.range' 0 (I.start j) ++ I.suffix j = List.range I.stop := by
    rw [List.range_eq_range',suffix]
    have t := List.range'_append_1 (s:=0) (m:=I.start j) (n:=I.stop-I.start j)
    rw [Nat.zero_add,Nat.add_sub_of_le (I.le j)] at t
    exact t
  rw [← e]
  exact List.sublist_append_right ..

theorem sum (f : Nat → Rat) (j : Nat) :
    total (I.suffix j) (increment f) = f I.stop - f (I.start j) := by
  rw [suffix,telescope,Nat.add_sub_of_le (I.le j)]

private theorem mx (x : Rat) : max 0 x = if 0 ≤ x then x else 0 := rfl

theorem width_pos (hk : 8 ≤ k) : 0 < I.width :=
  Rat.mul_pos (unit_bounds hk).1 (Rat.inv_pos.mpr (Rat.natCast_pos.mpr I.many))

theorem step (hk : 8 ≤ k) (s : Nat) : increment I.used s ≤ I.width := by
  have := I.width_pos hk
  unfold increment used
  rw [Rat.natCast_add,Rat.natCast_ofNat,mx,mx]
  split <;> split <;> grind

theorem full (hk : 8 ≤ k) :
    1-unit k-2/(mBase k:Rat) ≤ total (I.suffix 0) (increment I.used) := by
  have e : (I.stop:Rat)*I.width = 1 - unit k := by
    have u : I.width * I.Z = unit k :=
      Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr I.many))
    have v : unit k * k = 1 := Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega)))
    have a := congrArg (fun n : Nat => (n:Rat)) (show k-1+1 = k by omega)
    rw [Rat.natCast_add,Rat.natCast_ofNat] at a
    rw [stop,Rat.natCast_mul,Rat.mul_assoc,Rat.mul_comm (I.Z:Rat),u]
    rw [show ((k-1:Nat):Rat) = (k:Rat)-1 by grind]
    grind
  have := I.upper
  have := I.lower
  rw [I.sum,show I.start 0 = 0 by simp [start],used,used,e,mx,mx]
  split <;> split <;> grind

theorem partial_sum {j : Nat} (hj : 1 ≤ j) (lj : j < k) :
    total (I.suffix j) (increment I.used) ≤ price k j := by
  have e : I.start j + j*I.Z = I.stop := by
    rw [start,if_neg (by omega)]
    exact Nat.sub_add_cancel (Nat.mul_le_mul_right _ (by omega))
  have a := congrArg (fun n : Nat => (n:Rat)) e
  rw [Rat.natCast_add,Rat.natCast_mul] at a
  have u : I.width * I.Z = unit k :=
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr I.many))
  have v : (I.stop:Rat)*I.width = (I.start j:Rat)*I.width + price k j := by
    rw [← a,Rat.add_mul,Rat.mul_assoc,Rat.mul_comm (I.Z:Rat),u]
    rfl
  have q : 0 ≤ price k j := Rat.mul_nonneg Rat.natCast_nonneg
    (Rat.le_of_lt (Rat.mul_pos (by decide) (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega)))))
  rw [I.sum,used,used,v,mx,mx]
  split <;> split <;> grind

end Intervals
end EH26.Extract
