module

public import EH26.MarkerRegister

/-! Expectations over independent samples from a finite law. Used
below for the bounded-number-of-specifying-draws argument. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker

open Erdos838.Core EH25.Geo

structure Dist (A : Type) where
  atoms : List A
  prob : A → Rat
  nonneg : ∀ a ∈ atoms, 0 ≤ prob a
  unit : total atoms prob = 1

variable {A Y : Type}

namespace Dist
variable (L : Dist A)

def mean (f : A → Rat) := total L.atoms fun x => L.prob x * f x

def draw : Nat → (List A → Rat) → Rat
  | 0, f => f []
  | n+1, f => L.mean fun x => draw n (fun xs => f (x::xs))

theorem constant (c : Rat) : L.mean (fun _ => c) = c := by
  unfold mean
  rw [total_right,L.unit,Rat.one_mul]

theorem mono {f g : A → Rat} (h : ∀ x ∈ L.atoms, f x ≤ g x) : L.mean f ≤ L.mean g :=
  total_le _ _ _ (fun x hx => Rat.mul_le_mul_of_nonneg_left (h x hx) (L.nonneg x hx))

theorem add (f g : A → Rat) : L.mean (fun x => f x + g x) = L.mean f + L.mean g := by
  unfold mean
  rw [← total_add]
  exact total_eq _ _ _ (fun _ _ => Rat.mul_add ..)

theorem scale (c : Rat) (f : A → Rat) : L.mean (fun x => c * f x) = c * L.mean f := by
  unfold mean
  rw [← total_mul]
  exact total_eq _ _ _ (fun _ _ => by grind)

theorem sum (ys : List Y) (f : A → Y → Rat) :
    L.mean (fun x => total ys (f x)) = total ys (fun y => L.mean (fun x => f x y)) := by
  unfold mean
  simp only [← total_mul]
  exact total_swap _ _ _

theorem exchange {B : Type} (M : Dist B) (f : A → B → Rat) :
    L.mean (fun x => M.mean (f x)) = M.mean (fun y => L.mean (fun x => f x y)) := by
  unfold mean
  simp only [← total_mul]
  rw [total_swap]
  apply total_eq
  intro y _
  exact total_eq _ _ _ (fun _ _ => by grind)

theorem draw_mono (n : Nat) {f g : List A → Rat}
    (h : ∀ xs, xs.length = n → xs ⊆ L.atoms → f xs ≤ g xs) : L.draw n f ≤ L.draw n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl (List.nil_subset _)
  | succ n ih =>
    rw [draw,draw]
    apply L.mono
    intro x hx
    apply ih
    intro xs len sub
    exact h (x::xs) (by simp [len]) (List.cons_subset.mpr ⟨hx,sub⟩)

theorem draw_const (n : Nat) (c : Rat) : L.draw n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [draw,ih,L.constant]

theorem draw_add (n : Nat) (f g : List A → Rat) :
    L.draw n (fun x => f x + g x) = L.draw n f + L.draw n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [draw,draw,draw]
    simp only [ih,L.add]

theorem draw_scale (n : Nat) (c : Rat) (f : List A → Rat) :
    L.draw n (fun x => c * f x) = c * L.draw n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [draw,draw]
    simp only [ih,L.scale]

theorem draw_sum (n : Nat) (ys : List Y) (f : List A → Y → Rat) :
    L.draw n (fun x => total ys (f x)) = total ys (fun y => L.draw n (fun x => f x y)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [draw]
    simp only [ih,L.sum,draw]

theorem commute (n : Nat) (f : A → List A → Rat) :
    L.mean (fun x => L.draw n (f x)) = L.draw n (fun ys => L.mean (fun x => f x ys)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [draw]
    rw [L.exchange L]
    exact congrArg L.mean (funext fun y => ih (fun x xs => f x (y::xs)))

theorem choose (n : Nat) (f : List A → Rat) (room : L.draw n f < 1) :
    ∃ xs, xs.length = n ∧ xs ⊆ L.atoms ∧ f xs < 1 := by
  apply Classical.byContradiction
  intro no
  have h : L.draw n (fun _ => 1) ≤ L.draw n f :=
    L.draw_mono n fun xs len sub => Rat.not_lt.mp fun v => no ⟨xs,len,sub,v⟩
  rw [L.draw_const] at h
  exact Rat.not_lt.mpr h room

end Dist
end EH26.Geo.Words.Game.Marker
