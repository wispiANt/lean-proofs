module

public import EH25.GeoContinuity

/-!
Couple the original leaf law to the one renormalized on the survivors.
List entries are equiprobable atoms. Each retained atom is paired with
itself k times and each removed atom is paired once with each survivor.
-/

@[expose] public section
namespace EH25.Geo
open Erdos838.Core
variable {X Y A H : Type}

def grid (xs : List X) (ys : List Y) (f : X → Y → A) :=
  xs.flatMap fun x => ys.map (f x)

theorem grid_len (xs : List X) (ys : List Y) (f : X → Y → A) :
    (grid xs ys f).length = xs.length*ys.length := by
  induction xs with
  | nil => simp [grid]
  | cons x xs ih =>
    change ((ys.map (f x)) ++ grid xs ys f).length = _
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem total_append (xs ys : List X) (f : X → Rat) :
    total (xs++ys) f = total xs f + total ys f := by
  induction xs <;> simp only [List.nil_append,List.cons_append,total] <;> grind

theorem grid_sum (xs : List X) (ys : List Y) (f : X → Y → A) (g : A → Rat) :
    total (grid xs ys f) g = total xs (fun x => total ys (fun y => g (f x y))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change total (ys.map (f x) ++ grid xs ys f) g = _
    rw [total_append,ih,total]
    have eq : total (ys.map (f x)) g = total ys (fun y => g (f x y)) := by
      rw [← total_map, List.map_map]
      exact total_map _ _
    rw [eq]

theorem grid_prod (xs : List X) (ys : List Y) (f : X → Y → A) (g : A → Rat) :
    prod (grid xs ys f) g = prod xs (fun x => prod ys (fun y => g (f x y))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change prod (ys.map (f x) ++ grid xs ys f) g = _
    rw [prod_append,ih,prod,prod_map]

end EH25.Geo
