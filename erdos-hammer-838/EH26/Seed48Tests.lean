module

public import EH26.FrameChange
public import EH26.Seed48Exterior

/-! Matrix tests for the empty word, singletons and same-color pairs.
The input column terms read only the active X and Z of one row. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Seed48
open Std Trajectory Gap45 Min47 EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {C F : Type} [Lean.Grind.Field F] [LT F] {m n k : Nat}

structure Layout (C : Type) (n m : Nat) where
  dim : C → Nat
  D : ∀ b, Fin (dim b) → Fin n → Fin m
  B : ∀ b, Fin n → Fin (dim b) → Fin m
  terms : Fin n → Term

def dot (f g : Fin k → Term) : Term :=
  (List.finRange k).foldr (fun i z => .add (.mul (f i) (g i)) z) (.int 0)

theorem dot_ok (e : Env F) (f g : Fin k → Term) :
    (dot f g).eval (ops F) e = total (List.finRange k)
      (fun i => (f i).eval (ops F) e * (g i).eval (ops F) e) := by
  unfold dot total
  induction List.finRange k with
  | nil => exact Subst.zero
  | cons i l ih => simp only [List.foldr_cons,Term.eval,ih]; rfl

def every (k : Nat) (f : Fin k → Sentence) := Sentence.all (List.finRange k) f

theorem every_ok (e : Env F) (f : Fin k → Sentence) :
    (every k f).holds (ops F) e ↔ ∀ i, (f i).holds (ops F) e := by
  rw [every,Sentence.all_iff]
  exact ⟨fun h i => h i (by simp [List.finRange]),fun h i _ => h i⟩

def row (i : Nat) : Env Term :=
  fun l _ j => if l = 0 then .var 1 i j else .var 2 i j

namespace Layout
variable (L : Layout C n m) (b : C)

def entry (j : Fin m) := Term.var 0 0 j.val

def V (i : Nat) (a : Fin n) := Subst.term (row i) (L.terms a)
def U (i : Nat) (a : Fin (L.dim b)) := dot (fun j => entry (L.D b a j)) (L.V i)

def inverse := every (L.dim b) fun i => every (L.dim b) fun j =>
  .equal (dot (fun a => entry (L.D b i a)) (fun a => entry (L.B b a j)))
    (if i = j then .int 1 else .int 0)

def column := Sentence.both
  (every n fun i => .equal (dot (fun j => entry (L.B b i j)) (L.U b 0)) (L.V 0 i))
  (every (L.dim b) fun j => .less (.int 0) (L.U b 0 j))

def grow := every (L.dim b) fun i => every (L.dim b) fun j =>
  if i < j then
    let a := Term.mul (L.U b 1 i) (L.U b 0 j)
    .less (.add a a) (.mul (L.U b 0 i) (L.U b 1 j))
  else .truth true

def tests [DecidableEq C] (colors : List C) :=
  Word46.frameTargets (colors.map L.inverse) (fun c => [L.column c]) (fun c => [L.grow c])

def readD (a : Fin m → F) : Rect F (L.dim b) n := fun i j => a (L.D b i j)
def readB (a : Fin m → F) : Rect F n (L.dim b) := fun i j => a (L.B b i j)

def vector (d : Data C F) (i : Index) : Col F n :=
  fun j => (L.terms j).eval (ops F) (fun l _ k => if l = 0 then d.X i k else d.Z i k)

theorem row_ok (d : Data C F) (a : Fin m → F) (goals : List C → List Sentence)
    (is : List Index) (i : Nat) (x : Index) (h : is[i]? = some x) (j : Fin n) :
    (L.V i j).eval (ops F) (env (world d goals) (List.ofFn a) is) = L.vector d x j := by
  apply Subst.eval
  intro l u v
  simp only [row]
  split <;> simp [Term.eval,env,world,Data.rows,h]

theorem entry_ok (d : Data C F) (a : Fin m → F) (goals : List C → List Sentence)
    (is : List Index) (j : Fin m) :
    (entry j).eval (ops F) (env (world d goals) (List.ofFn a) is) = a j := by
  simp [entry,Term.eval,env,j.isLt]

theorem U_ok (d : Data C F) (a : Fin m → F) (goals : List C → List Sentence)
    (is : List Index) (i : Nat) (x : Index) (h : is[i]? = some x) (j : Fin (L.dim b)) :
    (L.U b i j).eval (ops F) (env (world d goals) (List.ofFn a) is) =
    applyMat (L.readD b a) (L.vector d x) j := by
  simp only [U,dot_ok,entry_ok,L.row_ok d a goals is i x h]
  rfl

variable (d : Data C F) (a : Fin m → F) (goals : List C → List Sentence)

theorem inv_ok :
    (L.inverse b).holds (ops F) (env (world d goals) (List.ofFn a) []) ↔
      compose (L.readD b a) (L.readB b a) = delta F := by
  simp only [inverse,every_ok,Sentence.holds,dot_ok,entry_ok,funext_iff,compose,delta,readD,readB]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  split
  · rw [Term.eval]; exact iff_of_eq (congrArg _ Lean.Grind.Ring.intCast_one)
  · rw [Term.eval]; exact iff_of_eq (congrArg _ Subst.zero)

theorem col_ok (x : Index) :
    (L.column b).holds (ops F) (env (world d goals) (List.ofFn a) [x]) ↔
    applyMat (L.readB b a) (applyMat (L.readD b a) (L.vector d x)) = L.vector d x ∧
    ∀ i, 0 < applyMat (L.readD b a) (L.vector d x) i := by
  simp only [column,Sentence.holds,every_ok,dot_ok,entry_ok,L.row_ok d a goals [x] 0 x rfl,
    L.U_ok b d a goals [x] 0 x rfl,Term.eval,funext_iff,Subst.zero]
  rfl

def Growth (D : Rect F k n) (v w : Col F n) :=
  ∀ i j, i < j →
    let z := applyMat D w i * applyMat D v j
    z+z < applyMat D v i * applyMat D w j

theorem grow_ok (x y : Index) :
    (L.grow b).holds (ops F) (env (world d goals) (List.ofFn a) [x,y]) ↔
    Growth (L.readD b a) (L.vector d x) (L.vector d y) := by
  simp only [grow,every_ok,Growth]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  split
  · rename_i h
    simp only [h,true_implies,Sentence.holds,Term.eval,L.U_ok b d a goals [x,y] 0 x rfl,
      L.U_ok b d a goals [x,y] 1 y rfl]
    rfl
  · rename_i h
    simp [h,Sentence.holds]

end Layout
end EH26.Frame.Seed48
