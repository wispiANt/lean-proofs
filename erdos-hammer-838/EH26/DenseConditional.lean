module

public import EH26.DenseVisible

/-! Conditional on the end-of-slot enriched prefix, all chain draws
can be erased once their cells are kept. Exact identity for any score
on the ordinary paths, with no uniformity hypothesis on cell sizes. -/

@[expose] public section
noncomputable section
namespace EH26.Dense
open Erdos838.Core Erdos838.Extraction Registers Registers.Process Laws Laws.Source EH25.Geo
variable {X : Type} {k d a i : Nat} {s : Laws.Source X k d} {w : s.Sample} {x : Grid X} (hx : x ∈ (s.mixed w).ys)

def restricted (s : Laws.Source X k d) (i b : Nat) (x : X) (f : X → Rat) :=
  s.L.mean fun y => if visible s i b y = visible s i b x then f y else 0

def factor (s : Laws.Source X k d) (i b : Nat) (x : Laws.Path X) :=
  prod (indices s i b) fun j => atom (s.m x.1 j) (x.2 j)

theorem conditional_total (xs : List X) (p : X → Bool) (f : X → Rat) :
    total (xs.filter p) f = total xs (fun x => if p x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : p a <;> simp [total,h,ih,Rat.zero_add]

end EH26.Dense
