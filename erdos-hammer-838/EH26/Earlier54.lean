module

public import EH26.Rank54

/-! Slot 0 is the predecessor (ignored for the initial cell), the next n
slots protect earlier columns, and slot n+1 is the current position. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Rank54
open Std Trajectory Place49 Cert50 Natural Valued
open Valued.Indexed hiding Index Source
variable {F C : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [Lean.Grind.OrderedRing F]

def before (back : Bool) (j i : Nat) := if back then i < j else j < i

def guard (back : Bool) : List (Nat × C) → Prop
  | [j,i] => before back j.1 i.1
  | _ => False

def allOf {X : Type} (f : X → Program C) : List X → Program C
  | [] => .literal true
  | x::xs => .both (f x) (allOf f xs)

variable {N : Nat} (w : World Unit (Fin N) F (Group F)) (d : Fin N → C)
  (ρ : Nat → Fin N)

local notation "sat" => Indexed.Source.holds (Natural.value F) w (guards d)

theorem all_iff {X : Type} (f : X → Program C) (xs : List X) :
    sat ρ (allOf f xs) ↔ ∀ x ∈ xs, sat ρ (f x) := by
  induction xs with
  | nil => simp [allOf,Indexed.Source.holds]
  | cons x xs ih => simp [allOf,Indexed.Source.holds,ih]

def restrict (back pred : Bool) (n : Nat) : Program C :=
  let atRank := fun j => Indexed.Source.guard (guard (C:=C) back) [j,n+1]
  .both (if pred then atRank 0 else .literal true)
    (allOf (fun j => atRank (j+1)) (List.range n))

def visit (back pred : Bool) (n : Nat) (p : Program C) : Program C :=
  .neg (.block (n+1) (.both (restrict back pred n) (.neg p)))

def legal (back pred : Bool) (n : Nat) (i : Fin N) (z : Nat → Fin N) :=
  (pred = true → before back (z 0).val i.val) ∧
    ∀ j < n, before back (z (j+1)).val i.val

theorem restrict_iff (back pred : Bool) (n : Nat) (z : Nat → Fin N) :
    sat (stack (n+1) z ρ) (restrict back pred n) ↔ legal back pred n (ρ 0) z := by
  unfold restrict legal
  cases pred <;> simp [Indexed.Source.holds,all_iff,guards,guard,stack] <;> grind

theorem visit_iff (back pred : Bool) (n : Nat) (p : Program C) :
    sat ρ (visit back pred n p) ↔
      ∀ z, legal back pred n (ρ 0) z → sat (stack (n+1) z ρ) p := by
  simp only [visit,Indexed.Source.holds,restrict_iff,not_exists,not_and,Classical.not_not]

def moves (back : Bool) (cap : Nat) (p : Bool → Nat → Program C) : Program C :=
  allOf (fun pred => allOf (fun n => visit back pred n (p pred n))
    (List.range (cap+1))) [false,true]

theorem moves_iff (back : Bool) (cap : Nat) (p : Bool → Nat → Program C) :
    sat ρ (moves back cap p) ↔
      ∀ pred, ∀ n ≤ cap, ∀ z, legal back pred n (ρ 0) z →
        sat (stack (n+1) z ρ) (p pred n) := by
  simp only [moves,all_iff,visit_iff,List.mem_range,Nat.lt_succ_iff]
  exact ⟨fun h b => h b (by cases b <;> simp),fun h b _ => h b⟩

def atRank (back : Bool) (xs : List Index) (i : Fin xs.length) := direction back (xs.get i)

theorem earlier (back : Bool) {xs : List Index} (inc : Increasing xs) (j i : Fin xs.length) :
    before back j.val i.val ↔ atRank back xs j < atRank back xs i := by
  have eq (a b : Fin xs.length) : a.val < b.val ↔ xs.get a < xs.get b := by
    have go (a b : Fin xs.length) (h : a.val < b.val) : xs.get a < xs.get b :=
      List.pairwise_iff_getElem.mp inc a.val b.val a.isLt b.isLt h
    refine ⟨go a b,fun h => ?_⟩
    by_cases e : a = b
    · subst b; exact False.elim (Lean.Grind.Preorder.lt_irrefl _ h)
    apply Classical.byContradiction; intro t
    exact Lean.Grind.Preorder.not_gt_of_lt h (go b a (by omega))
  cases back
  · exact eq j i
  rw [before,if_pos rfl,eq]
  exact ⟨rev_lt _ _,fun h => by
    have k := rev_lt _ _ (show rev (xs.get j) < rev (xs.get i) from h)
    simpa only [rev_twice] using k⟩

end EH26.Frame.Rank54
