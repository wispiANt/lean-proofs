module

public import RainbowP5.Raw

@[expose] public section
namespace RainbowP5
open Lean.Grind Std OrderedRing
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- A finite nonnegative measure on the 64 labels, given by its integral. -/
structure Measure (R : Type) [CommRing R] [LE R] where
  I : (Label → R) → R
  add : ∀ f g, I (fun x => f x + g x) = I f + I g
  mul : ∀ (k : R) f, I (fun x => k * f x) = k * I f
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → I f ≤ I g
  swap : ∀ f : Label → Label → R,
    I (fun x => I (f x)) = I (fun y => I (fun x => f x y))

namespace Measure
variable (μ : Measure R)

def total := μ.I fun _ => 1

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem const (k : R) : μ.I (fun _ => k) = k * μ.total := by
  have := μ.mul k (fun _ => 1)
  simp only [Semiring.mul_one] at this
  exact this

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem sub (f g : Label → R) :
    μ.I (fun x => f x - g x) = μ.I f - μ.I g := by
  have := μ.add (fun x => f x - g x) g
  rw [show (fun x => f x - g x + g x) = f from funext fun x => by grind] at this
  grind

theorem nonpos {f : Label → R} (h : ∀ x, f x ≤ 0) : μ.I f ≤ 0 := by
  have hh := μ.mono (g := fun _ => 0) h
  rw [const] at hh
  grind

theorem nonneg {f : Label → R} (h : ∀ x, 0 ≤ f x) : 0 ≤ μ.I f := by
  have hh := μ.mono (f := fun _ => 0) h
  rw [const] at hh
  grind

def push (t : Label → Label) : Measure R where
  I f := μ.I fun x => f (t x)
  add f g := μ.add (fun x => f (t x)) (fun x => g (t x))
  mul k f := μ.mul k (fun x => f (t x))
  mono h := μ.mono fun x => h (t x)
  swap f := μ.swap (fun x y => f (t x) (t y))

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
def integrate (w : Label → R) : List Label → (Label → R) → R
  | [], _ => 0
  | x::l, f => w x * f x + integrate w l f

variable (w : Label → R)
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem integral_add (l : List Label) (f g : Label → R) :
    integrate w l (fun x => f x + g x) = integrate w l f + integrate w l g := by
  induction l <;> simp only [integrate] <;> grind -abstractProof

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem integral_mul (l : List Label) (k : R) (f : Label → R) :
    integrate w l (fun x => k * f x) = k * integrate w l f := by
  induction l <;> simp only [integrate] <;> grind -abstractProof

/-- Concrete realization for any mass vector. -/
def ofWeights (hw : ∀ i, 0 ≤ w i) : Measure R where
  I := integrate w (List.finRange 64)
  add := integral_add w _
  mul := integral_mul w _
  mono := by
    intro f g h
    generalize List.finRange 64 = l
    induction l with
    | nil => simp only [integrate]; grind -abstractProof
    | cons x l ih =>
      have := mul_le_mul_of_nonneg_left (h x) (hw x)
      simp only [integrate]; grind -abstractProof
  swap := by
    intro f
    suffices ∀ l r : List Label, integrate w l (fun x => integrate w r (f x)) =
        integrate w r (fun y => integrate w l (fun x => f x y)) from this _ _
    intro l r
    induction l with
    | nil =>
      simp only [integrate]
      induction r with
      | nil => rfl
      | cons x r ih => rw [integrate,← ih]; grind -abstractProof
    | cons x l ih => simp only [integrate,integral_add,integral_mul,ih]

end Measure
end RainbowP5
