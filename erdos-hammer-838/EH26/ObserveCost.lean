module

public import EH26.ObserveDyadic

/-! Dyadic entropy charges, and an integer enclosure for the register input. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}


namespace Potential
variable {x : Rat}

private theorem slow (n : Nat) : 2*(n:Rat) ≤ (2:Rat)^n := by
  induction n with
  | zero => rw [Rat.natCast_ofNat,Rat.pow_zero]; grind
  | succ n ih =>
    rw [Rat.natCast_add,Rat.natCast_ofNat,Rat.pow_succ]
    cases n with
    | zero => rw [Rat.natCast_ofNat,Rat.pow_zero]; grind
    | succ n =>
      rw [Rat.natCast_add,Rat.natCast_ofNat] at ih ⊢
      have := Rat.natCast_nonneg (a:=n)
      grind

def cost (x : Rat) := x * value x

theorem small (h : 0 < x) (u : x ≤ 1) : cost x ≤ 1 := by
  have b := ceiling h u
  have e := upper h _ (crossing h).1
  have l := Rat.mul_le_mul_of_nonneg_right (slow (level x)) (Rat.le_of_lt h)
  have := Rat.mul_le_mul_of_nonneg_left e (Rat.le_of_lt h)
  unfold cost
  grind

theorem free (h : 0 < x) (u : x ≤ 1) : cost x ≤ 2*(1-x) := by
  by_cases e : 1 ≤ 2*x
  · unfold cost
    rw [short h u e]
    have := Rat.mul_le_mul_of_nonneg_right u (show 0 ≤ 2*(1-x) by grind)
    grind
  have := small h u; grind

theorem tail (h : 0 < x) (u : x ≤ 1) (n : Nat) :
    cost x ≤ n*x + (1/2:Rat)^n := by
  induction n generalizing x with
  | zero =>
    rw [Rat.pow_zero,Rat.natCast_ofNat,Rat.zero_mul,Rat.zero_add]; exact small h u
  | succ n ih =>
    have v : (1/2:Rat)*2=1 := by decide +kernel
    have b := Rat.pow_nonneg (n:=n) (show (0:Rat) ≤ 1/2 by decide +kernel)
    rw [Rat.pow_succ,Rat.natCast_add,Rat.natCast_ofNat]
    by_cases q : 1 ≤ 2*x
    · have a := upper h 1 (by rw [Rat.pow_one]; exact q)
      rw [Rat.natCast_ofNat] at a
      have := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt h)
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a:=n)) (Rat.le_of_lt h)
      have := Rat.mul_nonneg b (show (0:Rat) ≤ 1/2 by decide +kernel)
      unfold cost; grind
    have a := ih (Rat.mul_pos (show (0:Rat) < 2 by decide) h) (by grind)
    unfold cost at *
    rw [halve h (Rat.not_le.mp q)]
    have := congrArg (fun p => p*((1/2:Rat)^n)) v
    grind

def bits (x : Rat) := level x - 1

theorem box (h : 0 < x) (u : x ≤ 1) : Box x (bits x) 2 ∧ (bits x:Rat) ≤ value x := by
  have a := crossing h
  have b := ceiling h u
  have c (n : Nat) : (2:Rat)^n*(1/2:Rat)^n = 1 := by
    rw [← pow_mul,show (2:Rat)*(1/2) = 1 by decide +kernel,one_pow]
  have t : bits x + 1 = level x ∨ (bits x = 0 ∧ level x = 0) := by unfold bits; omega
  constructor
  · apply Box.dyadic h u
    · apply Rat.le_of_mul_le_mul_left _ (Rat.pow_pos (n:=bits x+1) (show 0 < (2:Rat) by decide))
      rw [c]
      rcases t with e|⟨e,q⟩
      · rw [e]; exact a.1
      rw [q,Rat.pow_zero] at a
      rw [e,Rat.pow_one]; grind
    · apply Rat.le_of_mul_le_mul_left _ (Rat.pow_pos (n:=bits x) (show 0 < (2:Rat) by decide))
      rw [c]
      rcases t with e|⟨e,q⟩
      · rw [← e,Rat.pow_succ] at b; grind
      rw [e,Rat.pow_zero]; grind
  · rcases t with e|⟨e,q⟩
    · have r := congrArg (fun i : Nat => (i:Rat)) e
      rw [Rat.natCast_add,Rat.natCast_ofNat] at r
      unfold value line; grind
    rw [e,Rat.natCast_ofNat]; exact nn h u

end Potential
end EH26.Observe
