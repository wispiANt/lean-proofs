module

public import EH26.RegisterVariation

/-! Equality of marginal laws of a slot probability converts to an
exact identity of powers, even with different empirical denominators. -/

@[expose] public section
namespace EH26.Registers
open Erdos838.Core EH25.Geo

variable {X Y T U : Type}

theorem total_flatten (xss : List (List X)) (f : X → Rat) :
    total xss.flatten f = total xss (fun xs => total xs f) := by
  induction xss <;> simp_all [total,total_append]

theorem total_repeat (xs : List X) (n : Nat) (f : X → Rat) :
    total (List.replicate n xs).flatten f = (n:Rat)*total xs f := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,total_append,ih,Rat.natCast_add,Rat.natCast_ofNat]
    grind

private theorem same_prod (xs ys : List Rat) (r s : Nat)
    (h : ∀ f : Rat → Rat, (r:Rat)*total xs f = s*total ys f) :
    (prod xs id)^r = (prod ys id)^s := by
  rw [← prod_repeat,← prod_repeat]
  apply prod_perm
  apply List.perm_iff_count.mpr
  intro a
  let g := fun x : Rat => if x = a then (1:Rat) else 0
  have count (l : List Rat) : total l g = (l.count a:Rat) := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.count_cons,total,ih,Rat.natCast_add]
      by_cases e : x = a <;> simp [g,e,Rat.add_comm]
  apply Rat.natCast_inj.mp
  rw [← count,← count,total_repeat,total_repeat,h]

def table (ts : List T) (rows : T → List X) (p : T → X → Rat) :=
  (ts.map (fun t => (rows t).map (p t))).flatten

theorem table_total (ts : List T) (rows : T → List X) (p : T → X → Rat) (f : Rat → Rat) :
    total (table ts rows p) f = total ts (fun t => total (rows t) (fun x => f (p t x))) := by
  simp only [table,total_flatten,mapped]

theorem table_prod (ts : List T) (rows : T → List X) (p : T → X → Rat) :
    prod (table ts rows p) id = prod ts (fun t => prod (rows t) (p t)) := by
  simp only [table,prod_flatten,prod_map,id]

theorem table_match (ts : List T) (rows : T → List X) (p : T → X → Rat)
    (us : List U) (cols : U → List Y) (q : U → Y → Rat) (r s : Nat)
    (h : ∀ f : Rat → Rat, (r:Rat)*total ts (fun t => total (rows t) (fun x => f (p t x))) =
      s*total us (fun u => total (cols u) (fun y => f (q u y)))) :
    (prod ts (fun t => prod (rows t) (p t)))^r =
    (prod us (fun u => prod (cols u) (q u)))^s := by
  rw [← table_prod,← table_prod]
  exact same_prod _ _ _ _ fun f => by rw [table_total,table_total,h]

end EH26.Registers
