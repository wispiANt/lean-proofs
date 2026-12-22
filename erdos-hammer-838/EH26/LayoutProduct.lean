module

public import EH26.LayoutSum

/-! Finite product variation. No differentiability or logarithm assumptions are needed. -/

@[expose] public section
noncomputable section
namespace EH26.Slack.Construction
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open R (rat)
open scoped Classical

variable {X : Type}

def product (xs : List X) (f : X → Rat) := xs.foldr (fun x p => f x * p) 1
def big (xs : List X) (f : X → R) := xs.foldr (fun x p => f x * p) 1

theorem prod_unit (xs : List X) (f : X → Rat) (h : ∀ x ∈ xs, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ product xs f ∧ product xs f ≤ 1 := by
  induction xs with
  | nil => exact ⟨(by decide : (0:Rat) ≤ 1), Rat.le_refl⟩
  | cons x xs ih =>
    have a := h x List.mem_cons_self
    obtain ⟨b,c⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    change 0 ≤ f x * product xs f ∧ f x * product xs f ≤ 1
    exact ⟨Rat.mul_nonneg a.1 b,by have := Rat.mul_le_mul_of_nonneg_left c a.1; grind⟩

theorem prod_positive (xs : List X) (f : X → Rat) (h : ∀ x ∈ xs, 0 < f x) :
    0 < product xs f := by
  induction xs with
  | nil => exact (by decide : (0:Rat) < 1)
  | cons x xs ih =>
    exact Rat.mul_pos (h x List.mem_cons_self)
      (ih fun _ m => h _ (List.mem_cons_of_mem _ m))

theorem factor_ne_zero (xs : List X) (f : X → R) (h : 0 < big xs f) :
    ∀ x ∈ xs, f x ≠ 0 := by
  suffices ∀ x ∈ xs, f x = 0 → big xs f = 0 from
    fun x hx e => R.lt_irrefl _ ((this x hx e) ▸ h)
  clear h
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro y hy e
    change f x * big xs f = 0
    rcases List.mem_cons.mp hy with rfl | m
    · grind
    rw [ih _ m e]
    grind

theorem prod_limit {xs : List X} {f : Nat → X → Rat} {g : X → R}
    (h : ∀ x ∈ xs, Approaches (fun n => f n x) (g x)) :
    Approaches (fun n => product xs (f n)) (big xs g) := by
  induction xs with
  | nil => exact Approaches.fixed 1
  | cons x xs ih =>
    exact (h x List.mem_cons_self).mul
      (ih fun _ m => h _ (List.mem_cons_of_mem _ m))

def move (t : Rat) (f b : X → Rat) (x : X) := f x + t * (b x - f x)

def rate (t : Rat) (f b : X → Rat) : List X → Rat
  | [] => 0
  | x::xs => (b x - f x) * product xs (move t f b) + f x * rate t f b xs

theorem secant (xs : List X) (t : Rat) (f b : X → Rat) :
    product xs (move t f b) - product xs f = t * rate t f b xs := by
  induction xs with
  | nil => change 1 - (1:Rat) = t * 0; grind
  | cons x xs ih =>
    change move t f b x * product xs (move t f b) - f x * product xs f = _
    rw [rate,show move t f b x = f x + t * (b x - f x) from rfl]
    grind

theorem rate_limit {xs : List X} {f : Nat → X → Rat} {g : X → R}
    {t : Nat → Rat} (ht : Approaches t 0)
    (h : ∀ x ∈ xs, Approaches (fun n => f n x) (g x))
    (p : ∀ x ∈ xs, g x ≠ 0) (b : X → Rat) :
    Approaches (fun n => rate (t n) (f n) b xs)
      (big xs g * sumR xs (fun x => rat (b x) * (g x)⁻¹ - 1)) := by
  induction xs with
  | nil =>
    rw [snil,show big [] g * 0 = 0 by grind]
    exact Approaches.fixed 0
  | cons x xs ih =>
    have a := h x List.mem_cons_self
    have u := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
      (fun _ m => p _ (List.mem_cons_of_mem _ m))
    have v : Approaches (fun n => product xs (move (t n) (f n) b)) (big xs g) := by
      apply prod_limit (f:=fun n => move (t n) (f n) b)
      intro y hy
      have z := h _ (List.mem_cons_of_mem x hy)
      have w := z.add (ht.mul ((Approaches.fixed (b y)).sub z))
      rw [show g y + 0 * (rat (b y) - g y) = g y by grind] at w
      exact w
    rw [scons,show big (x::xs) g = g x * big xs g from rfl]
    have e (d : R) : (g x * big xs g) * (rat (b x) * (g x)⁻¹ - 1 + d) =
        (rat (b x) - g x) * big xs g + g x * (big xs g * d) := by
      have := R.mul_inv (p x List.mem_cons_self)
      grind
    rw [e]
    exact (((Approaches.fixed _).sub a).mul v).add (a.mul u)

end EH26.Slack.Construction
