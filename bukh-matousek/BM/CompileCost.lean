module

public import BM.Statement
public import BM.Scale
public import EH26.FrameTerms

@[expose] public section

/-! Compare two monomial costs in a single tuple test. The common
indices select the coefficient values, one coordinate index per
role selects a value on each side. -/
namespace BM.Compile
open Lean.Grind Std EH26.Frame EH26.Frame.Linear BM.Scale
open EH26.Valued (unit coordinate unit_dot)
variable {k r : Nat} {G : Type} [IntModule G]

theorem diff_eq (a b : Nat) (x : List G) :
    dot (diff a b) x = coordinate x a - coordinate x b := by
  rw [diff,dot_sum,dot_neg,unit_dot,unit_dot,AddCommGroup.sub_eq_add_neg]

def cols (r : Nat) (w : Fin k → List G) : Columns G (fun _ : Fin k => r) :=
  fun i j => coordinate (w i) j.val

theorem cost_eq (a b : Nat) (u v : Fin k → Fin r) (y : List G) (w : Fin k → List G) :
    (cheaper a b u v).val y ((List.finRange k).map w) =
      cost (cols r w) u (coordinate y a) (List.finRange k) -
      cost (cols r w) v (coordinate y b) (List.finRange k) := by
  simp only [cheaper,Test.val,diff_eq]
  induction List.finRange k with
  | nil => simp [cost,AddCommMonoid.add_zero]
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.zipWith_cons_cons,List.sum_cons,diff_eq]
    simp only [cost,List.foldr_cons,cols] at ih ⊢
    grind

variable [LT G] [LE G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]

theorem cheaper_iff (a b : Nat) (u v : Fin k → Fin r) (y : List G) (w : Fin k → List G) :
    (cheaper a b u v).ok y ((List.finRange k).map w) ↔
      cost (cols r w) u (coordinate y a) (List.finRange k) <
      cost (cols r w) v (coordinate y b) (List.finRange k) := by
  rw [Test.ok,cost_eq]
  unfold sgn cheaper
  split <;> grind

omit [LE G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem holds_iff (t : Test) (k : Nat) (h : t.each.length = k) (y : List G) (xs : List (List G)) :
    t.holds y xs ↔ ∀ w : Fin k → List G, ((List.finRange k).map w).Sublist xs →
      t.ok y ((List.finRange k).map w) := by
  constructor
  · exact fun a w sub => a _ sub (by simp [h])
  · intro a zs sub l
    have e := l.trans h
    clear h
    subst k
    have eq : (List.finRange zs.length).map zs.get = zs := by
      apply List.ext_getElem <;> simp
    have b := a zs.get (by rwa [eq])
    rwa [eq] at b

theorem holds_cheaper (a b : Nat) (u v : Fin k → Fin r) (y : List G) (xs : List (List G)) :
    (cheaper a b u v).holds y xs ↔
      ∀ w : Fin k → List G, ((List.finRange k).map w).Sublist xs →
      cost (cols r w) u (coordinate y a) (List.finRange k) <
      cost (cols r w) v (coordinate y b) (List.finRange k) := by
  rw [holds_iff _ k (by simp [cheaper])]
  simp only [cheaper_iff]

end BM.Compile
