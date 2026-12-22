module

public import EH26.ParamVariation

/-! A bit of the ordinary path can influence subsequent observations
only through its posterior. Orthogonality telescopes even for adaptive
bits fixed by earlier histories. -/

@[expose] public section
namespace EH26.Param
open Registers Erdos838.Core EH25.Geo

variable {X : Type} (xs : List X)

theorem conditional_mean (h : X → Nat) (f g : X → Rat)
    (fixed : ∀ x ∈ xs, ∀ y ∈ xs, h x = h y → g x = g y) :
    total xs (fun x => g x * posterior xs h x f) = total xs (fun x => g x * f x) := by
  rw [← posterior_total xs h (fun x => g x*f x)]
  apply total_eq
  intro x hx
  unfold posterior
  rw [Rat.div_def,Rat.div_def,← Rat.mul_assoc,← total_mul]
  apply congrArg (· * _)
  apply total_eq
  intro y hy
  split
  · next e => rw [← fixed y hy x hx e]
  exact Rat.mul_zero _

def forecast (h : Nat → X → Nat) (f : X → Rat) (i : Nat) (x : X) :=
  posterior xs (h i) x f
def distanceOne (a b : Rat) := if a ≤ b then b-a else a-b
def change (h : Nat → X → Nat) (f : X → Rat) (i : Nat) (x : X) :=
  distanceOne (forecast xs h f i x) (forecast xs h f (i+1) x)

theorem change_nn (h : Nat → X → Nat) (f : X → Rat) (i : Nat) (x : X) :
    0 ≤ change xs h f i x := by
  unfold change distanceOne
  split <;> grind

theorem variance (h : Nat → X → Nat) (f : X → Rat) (i : Nat)
    (refines : ∀ x ∈ xs, ∀ y ∈ xs, h (i+1) x = h (i+1) y → h i x = h i y) :
    total xs (fun x => (change xs h f i x)^2) =
    total xs (fun x => (forecast xs h f (i+1) x)^2) -
    total xs (fun x => (forecast xs h f i x)^2) := by
  let a := forecast xs h f i
  let b := forecast xs h f (i+1)
  have fixed (x y : X) (e : h i x = h i y) : a x = a y := by
    simp only [a,forecast,posterior,e]
  have u : total xs (fun x => a x*b x) = total xs (fun x => a x*a x) :=
    (conditional_mean xs (h (i+1)) f a (fun x hx y hy e => fixed x y (refines x hx y hy e))).trans
      (conditional_mean xs (h i) f a (fun x _ y _ => fixed x y)).symm
  have e (x : X) : (change xs h f i x)^2 = b x*b x+a x*a x-2*(a x*b x) := by
    change distanceOne (a x) (b x) ^ 2 = _
    rw [Rat.pow_succ,Rat.pow_one,distanceOne]
    split <;> grind
  simp only [e,total_sub,total_add,total_mul,u,Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
  unfold a b
  grind

theorem variation_energy (h : Nat → X → Nat) (f : X → Rat) (T : Nat)
    (refines : ∀ i < T, ∀ x ∈ xs, ∀ y ∈ xs, h (i+1) x = h (i+1) y → h i x = h i y)
    (bit : ∀ x ∈ xs, f x = 0 ∨ f x = 1) :
    total (List.range T) (fun i => total xs (fun x => (change xs h f i x)^2)) ≤ xs.length := by
  let P := fun i => total xs (fun x => (forecast xs h f i x)^2)
  have e : total (List.range T) (fun i => total xs (fun x => (change xs h f i x)^2)) =
      total (List.range T) (Extract.increment P) :=
    total_eq _ _ _ fun i hi => variance xs h f i (refines i (List.mem_range.mp hi))
  have nn : 0 ≤ P 0 := total_nonneg _ _ (fun x _ => by
    rw [Rat.pow_succ,Rat.pow_one]; exact sq_nn _)
  have u : P T ≤ (xs.length:Rat) := by
    have v := conditional_mean xs (h T) f (forecast xs h f T) (fun _ _ _ _ t => by
      simp only [forecast,posterior,t])
    unfold P
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
    change total xs (fun x => forecast xs h f T x * posterior xs (h T) x f) ≤ _
    rw [v]
    have b : total xs (fun x => f x*f x) ≤ (xs.length:Rat) := by
      have a := total_mono_bound xs (fun x => f x*f x) 1 (fun x hx => by
        rcases bit x hx with z|z <;> rw [z] <;> decide +kernel)
      rwa [Rat.mul_one] at a
    have c := total_nonneg xs (fun x => f x*f x + forecast xs h f T x*forecast xs h f T x -
      2*(forecast xs h f T x*f x)) (fun x _ => by
        have := sq_nn (f x - forecast xs h f T x)
        grind)
    rw [total_sub,total_add,total_mul] at c
    unfold forecast at *
    grind
  rw [e,List.range_eq_range',Extract.telescope,Nat.zero_add]
  grind

end EH26.Param
