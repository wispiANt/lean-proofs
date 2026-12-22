module

public import EH26.RegisterDyadic
public import EH26.RegisterPlan

/-! Finite form of the passage of the overshoot bound. At an
endpoint the posterior can exceed its clipped target by at most two
maximum dense factors and all other gains. -/

@[expose] public section
namespace EH26.Registers
open Erdos838.Core EH25.Geo

theorem Box.exit {y v w z t : Rat} {c g : Nat}
    (py : 0 < y) (uy : y ≤ 1) (target : Box v t 2)
    (peak : Box w c 2) (rest : Box z g 2) (crossed : v ≤ y)
    (overshoot : y*w*w*z ≤ v) : Box y t (2*c+g+12) := by
  obtain ⟨n,h⟩ := Box.bin py uy
  have := target.compare h crossed
  have := (((h.mul peak).mul peak).mul rest).compare target overshoot
  have := Rat.natCast_nonneg (a:=c)
  have := Rat.natCast_nonneg (a:=g)
  apply h.move <;> grind

theorem Account.old_range {X I : Type} [DecidableEq I] (a : Account X I)
    (x : X) (hx : x ∈ a.xs) (s : Nat) : 0 < a.old s x ∧ a.old s x ≤ 1 :=
  prod_range _ _ (fun _ _ => ⟨prob_p _ _ _ x hx,prob_unit _ _ _ x hx⟩)

variable {X I : Type} [DecidableEq I]

structure Exits (a : Account X I) (q B d : Nat) (length : I → Nat → Rat) where
  tests : Nat → List (Process.Test X)
  few : ∀ i < q, ∀ T, Occurs (Process.compile (tests i) a.xs a.pos).trees T → T.atoms.length ≤ B
  j : X → Nat
  mem : ∀ x ∈ a.xs, j x < q
  c : X → Nat
  peak : ∀ x ∈ a.xs, Box (Process.odds (tests (j x)) a.xs a.pos x) (c x) 2
  rest : X → Rat
  g : X → Nat
  cost : ∀ x ∈ a.xs, Box (rest x) (g x) 2
  target : I → Nat → Rat
  measured : ∀ i, ∀ s ∈ a.slots, target i s - target i (s+1) = d*length i s
  post : X → Nat → Rat
  exit : ∀ x ∈ a.xs, ∀ s ∈ a.slots, ∀ t, (t = s ∨ t = s+1) →
    0 < post x t ∧ post x t ≤ 1 ∧ ∃ v, Box v (target (a.cls x) t) 2 ∧ v ≤ post x t ∧
      post x t * Process.odds (tests (j x)) a.xs a.pos x *
        Process.odds (tests (j x)) a.xs a.pos x * rest x ≤ v
  balance : ∀ x ∈ a.xs, ∀ s ∈ a.slots,
    ∃ w, rest x ≤ w ∧ w ≤ 1 ∧ a.old s x * post x (s+1) * w = post x s

namespace Exits
variable {a : Account X I} {q B d : Nat} {length : I → Nat → Rat} (z : Exits a q B d length)

def error (x : X) (_ : Nat) := 4*(z.c x:Rat)+3*z.g x+34

theorem path (x : X) (hx : x ∈ a.xs) (s : Nat) (hs : s ∈ a.slots) :
    Box (a.old s x) (d*length (a.cls x) s) (z.error x s) := by
  have charge (t : Nat) (ht : t = s ∨ t = s+1) :
      Box (z.post x t) (z.target (a.cls x) t) (2*(z.c x:Rat)+z.g x+12) := by
    obtain ⟨p,u,v,r,l,h⟩ := z.exit x hx s hs t ht
    exact Box.exit p u r (z.peak x hx) (z.cost x hx) l h
  obtain ⟨w,p,u,e⟩ := z.balance x hx s hs
  have pos : 0 < w := by
    obtain ⟨_,h,_⟩ := z.cost x hx
    have := h.lo
    grind
  obtain ⟨n,h⟩ := Box.bin pos u
  have := (z.cost x hx).compare h p
  obtain ⟨po,uo⟩ := a.old_range x hx s
  have b := Box.slot_cost po uo (charge s (.inl rfl)) (charge (s+1) (.inr rfl)) h
    Rat.natCast_nonneg e
  rw [← z.measured _ s hs]
  unfold error
  apply b.move <;> grind

def budget (n : Nat) :=
  (a.slots.length:Rat) * (((a.xs.length:Rat)*(4*n+42)) + 3*total a.xs (fun x => (z.g x:Rat)))

theorem bound {n : Nat} (size : (q:Rat)*B ≤ (2:Rat)^n) :
    Rows.pathBudget (a:=a) z.error ≤ z.budget n := by
  have b := Process.maximum a.xs a.pos z.tests q B n size z.few z.j z.mem
    (fun x => (z.c x:Rat)) (fun _ => 2) z.peak
  rw [total_const] at b
  unfold Rows.pathBudget error budget
  simp only [total_const,total_mul,total_add]
  apply Rat.mul_le_mul_of_nonneg_left _ Rat.natCast_nonneg
  grind

end Exits
end EH26.Registers
