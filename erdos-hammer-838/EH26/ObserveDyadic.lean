module

public import EH26.ObservePotential
public import EH26.RegisterDyadic

/-! A rational substitute for logarithmic entropy accounting. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}

namespace Potential
variable {x y : Rat}

theorem short (h : 0 < x) (u : x ≤ 1) (q : 1 ≤ 2*x) : value x = 2*(1-x) := by
  have a := lower h 1
  rw [line,Rat.pow_one,Rat.natCast_ofNat] at a
  have v : level x ≤ 1 := (crossing h).2 1 (by rw [Rat.pow_one]; exact q)
  unfold value line at *
  rcases (show level x = 0 ∨ level x = 1 by omega) with e|e
  · rw [e,Rat.pow_zero,Rat.natCast_ofNat] at a ⊢; grind
  rw [e,Rat.pow_one,Rat.natCast_ofNat]; grind

theorem ceiling (h : 0 < x) (u : x ≤ 1) : (2:Rat)^level x*x ≤ 2 := by
  have m := (crossing h).2
  cases e : level x with
  | zero => rw [Rat.pow_zero,Rat.one_mul]; grind
  | succ n =>
    have b : ¬ 1 ≤ (2:Rat)^n*x := by intro a; have := m n a; omega
    rw [Rat.pow_succ]; grind

theorem halve (h : 0 < x) (q : 2*x < 1) : value x = value (2*x)+1 := by
  have t : 0 < 2*x := Rat.mul_pos (by decide) h
  have a (i) : line (i+1) x = line i (2*x)+1 := by
    rw [line,line,Rat.pow_succ,Rat.natCast_add,Rat.natCast_ofNat]; grind
  have b := lower h (level (2*x)+1)
  rw [a] at b
  change value (2*x)+1 ≤ value x at b
  have v := (crossing h).1
  cases e : level x with
  | zero => rw [e,Rat.pow_zero] at v; grind
  | succ n =>
    have w := lower t n
    unfold value at b ⊢
    rw [e,a] at b ⊢
    unfold value at w
    grind

theorem product (hx : 0 < x) (ux : x ≤ 1) (hy : 0 < y) (uy : y ≤ 1) :
    value y ≤ 2*(value (x*y)-value x) ∧ value (x*y) ≤ value x+2*value y := by
  generalize e : level y = n
  induction n using Nat.strongRecOn generalizing y with
  | ind n ih =>
    have h := Rat.mul_pos hx hy
    have u := Rat.mul_le_mul_of_nonneg_right ux (Rat.le_of_lt hy)
    by_cases b : 1 ≤ 2*y
    · have l := step h hx uy (Rat.le_refl (a:=x*y))
      have t := ceiling h (by grind)
      have a := Rat.mul_le_mul_of_nonneg_left b (Rat.le_of_lt
        (Rat.mul_pos (Rat.pow_pos (n:=level (x*y)) (show (0:Rat) < 2 by decide)) hx))
      have c := Rat.mul_le_mul_of_nonneg_right
        (show (2:Rat)^level (x*y)*x ≤ 4 by grind) (show 0 ≤ 1-y by grind)
      have v := lower hx (level (x*y))
      rw [short hy uy b]
      unfold value line at l v ⊢
      constructor <;> grind
    have p := Rat.mul_pos (show (0:Rat) < 2 by decide) hy
    have q := Rat.not_le.mp b
    have m : level (2*y) < n := by
      have r := (crossing hy).1
      rw [e] at r
      cases n with
      | zero => rw [Rat.pow_zero] at r; grind
      | succ n =>
        rw [Rat.pow_succ] at r
        exact Nat.lt_succ_of_le ((crossing p).2 n (by grind))
    obtain ⟨v,w⟩ := ih _ m p (Rat.le_of_lt q) rfl
    rw [halve hy q,halve h (by grind),show 2*(x*y)=x*(2*y) by grind]
    constructor <;> grind

end Potential
end EH26.Observe
