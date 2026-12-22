module

public import Erdos838.Extraction
public import Erdos838.Grid

/-!
Marked path comparison, in cross-multiplied rational form. A k-way fork is
a group of k−1 binary forks at the same posterior. The two kinds of draws
have different effects on the probability of generating a witness.
-/

@[expose] public section
namespace EH25.Geo
open Erdos838.Core Erdos838.Extraction

theorem mul_le {a b c d : Rat} (ab : a ≤ b) (cd : c ≤ d) (hc : 0 ≤ c)
    (hb : 0 ≤ b) : a*c ≤ b*d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ab hc)
    (Rat.mul_le_mul_of_nonneg_left cd hb)

theorem pow_add (a : Rat) (n m : Nat) : a^(n+m) = a^n*a^m := by
  induction m with
  | zero => simp
  | succ m ih => rw [← Nat.add_assoc, Rat.pow_succ, ih, Rat.pow_succ a m, Rat.mul_assoc]

theorem pow_mul (a b : Rat) (n : Nat) : (a*b)^n = a^n*b^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Rat.pow_succ, ih, Rat.pow_succ a, Rat.pow_succ b]; grind

theorem pow_mono {a b : Rat} (p : 0 ≤ a) (q : a ≤ b) (n : Nat) : a^n ≤ b^n := by
  induction n with
  | zero => rw [Rat.pow_zero, Rat.pow_zero]; exact Rat.le_refl
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact mul_le ih q p (Rat.pow_nonneg (Rat.le_trans p q))

theorem pow_inc {a : Rat} (p : 1 ≤ a) {n m : Nat} (le : n ≤ m) : a^n ≤ a^m := by
  induction le with
  | refl => exact Rat.le_refl
  | @step k _ ih =>
    have h := Rat.mul_le_mul_of_nonneg_left p
      (Rat.pow_nonneg (n := k) (show 0 ≤ a by grind))
    rw [Rat.pow_succ]
    rw [Rat.mul_one] at h
    exact Rat.le_trans ih h


theorem total_mono_bound {X : Type} (xs : List X) (f : X → Rat) (c : Rat)
    (le : ∀ x ∈ xs, f x ≤ c) : total xs f ≤ xs.length*c :=
  Rat.le_trans (total_le xs f (fun _ => c) le) (by rw [total_const]; exact Rat.le_refl)

theorem total_nonneg {X : Type} (xs : List X) (f : X → Rat)
    (le : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ total xs f := by
  have := total_le xs (fun _ => 0) f le
  rwa [total_const, Rat.mul_zero] at this

theorem total_eq {X : Type} (xs : List X) (f g : X → Rat)
    (eq : ∀ x ∈ xs, f x = g x) : total xs f = total xs g :=
  Rat.le_antisymm (total_le xs _ _ fun x hx => by rw [eq x hx]; exact Rat.le_refl)
    (total_le xs _ _ fun x hx => by rw [eq x hx]; exact Rat.le_refl)

theorem total_swap {X Y : Type} (xs : List X) (ys : List Y) (f : X → Y → Rat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [total, total_const]
  | cons x xs ih => simp only [total, ih, total_add]

end EH25.Geo
