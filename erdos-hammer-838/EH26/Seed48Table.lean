module

public import EH26.Seed48Box

/-! Pass between the raw matrix table and the bounded tuple in both
directions, preserving the entire ordered-field type. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Seed48
open Std Trajectory Min47 EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {C F : Type} [Lean.Grind.Field F] [LT F] {m : Nat}

def replace : Env Term
  | 0,_,j => .var 0 0 j
  | l+1,i,j => .var (l+2) i j

def related (decode : Bool) (j : Nat) :=
  let u := Term.var 0 0 j
  let v := Term.var 1 0 j
  if decode then graph u v else graph v u

def swap (m : Nat) (decode : Bool) (p : Sentence) :=
  Sentence.ex 1 m (.both (.all (List.finRange m) (fun j => related decode j.val))
    (Subst.apply replace p))

def addRow (e : Env F) (a : Fin m → F) :=
  extend (ops F) (k:=1) (fun _ => a) e

theorem newRow (r : World C F) (vs : List F) (is : List Index) (a : Fin m → F) :
    Subst.Realizes replace (addRow (env r vs is) a) (env r (List.ofFn a) is) := by
  intro l i j
  cases l with
  | succ l => cases l with
    | zero => rfl
    | succ l => cases l with
      | zero => rfl
      | succ l => cases l <;> rfl
  | zero =>
    simp [replace,addRow,Term.eval,extend,env,List.getElem?_ofFn]
    split <;> simp [Subst.zero]

variable [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]

theorem swap_iff (r : World C F) (vs : List F) (is : List Index)
    (b : Bool) (p : Sentence) :
    (swap m b p).holds (ops F) (env r vs is) ↔
    ∃ a : Fin m → F, (∀ j : Fin m, if b then vs[j.val]?.getD 0 = box (a j)
      else a j = box (vs[j.val]?.getD 0)) ∧ p.holds (ops F) (env r (List.ofFn a) is) := by
  rw [swap,Sentence.one_row]
  apply exists_congr
  intro a
  rw [Sentence.holds,Sentence.all_iff]
  refine and_congr ?_ (Subst.holds (newRow r vs is a) p)
  apply forall_congr'
  intro j
  rw [show (j ∈ List.finRange m) = True by simp [List.finRange],true_implies]
  cases b <;> simp [related,graph_ok,Term.eval,extend,j.isLt,env]

def boxed (a : Fin m → F) := List.ofFn (fun j => box (a j))

theorem decode (r : World C F) (is : List Index) (a : Fin m → F) (p : Sentence) :
    (swap m true p).holds (ops F) (env r (boxed a) is) ↔
      p.holds (ops F) (env r (List.ofFn a) is) := by
  rw [swap_iff]
  constructor
  · rintro ⟨b,h,u⟩
    have e : a = b := by
      funext j
      exact inj (by simpa [boxed,List.getElem?_ofFn,j.isLt] using h j)
    rwa [e]
  exact fun h => ⟨a,fun j => by simp [boxed,j.isLt],h⟩

theorem encode (r : World C F) (is : List Index) (a : Fin m → F) (p : Sentence) :
    (swap m false p).holds (ops F) (env r (List.ofFn a) is) ↔
      p.holds (ops F) (env r (boxed a) is) := by
  rw [swap_iff]
  constructor
  · rintro ⟨b,h,u⟩
    have e : b = fun j => box (a j) := by
      funext j
      simpa [j.isLt] using h j
    rwa [e] at u
  exact fun h => ⟨_,fun j => by simp [j.isLt],h⟩

end EH26.Frame.Seed48
