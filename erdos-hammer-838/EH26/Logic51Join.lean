module

public import EH26.Cell48Extension
public import EH26.ValuedRename

/-! Track interleaved free scalar blocks by capture-free
renaming. Separating field from group slots permits unrelated parameter
tuples on either side of a conjunction. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Logic51
open Std Trajectory Valued
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni

def interleave {V : Type} (x y : Nat → V) (d : Nat) :=
  if d % 2 = 0 then x (d/2) else y (d/2)

def left (d : Nat) := d*2
def right (d : Nat) := d*2+1

theorem first {V : Type} (x y : Nat → V) : Reads left (interleave x y) x := by
  intro d
  simp [left,interleave]

theorem second {V : Type} (x y : Nat → V) : Reads right (interleave x y) y := by
  intro d
  simp only [right,interleave,show (d*2+1)%2 ≠ 0 by omega,↓reduceIte,
    show (d*2+1)/2 = d by omega]

theorem chain {V : Type} {x y z : Nat → V} {f g : Ren}
    (h : Reads f x y) (k : Reads g y z) : Reads (f ∘ g) x z :=
  fun i => (h _).trans (k i)

variable {F : Type}

theorem merge {x y z : Env F} {f g : Ren} (h : Reads f z x) (k : Reads g z y) :
    Reads (interleave f g) z (Cell48.join x y) := by
  intro d
  unfold interleave Cell48.join
  split
  · exact h _
  · exact k _

variable [Lean.Grind.Field F] [LT F]

theorem binder (x e : Env F) (a : F) :
    Reads (interleave (bump left) (fun i => right i + 1)) (adj (Cell48.join x e) a)
      (Cell48.join (adj x a) e) :=
  merge ((first x e).matrix (k:=1) (d:=1) (fun _ _ => a)) (fun i => second x e i)

def padding (e : Env F) : Env F
  | 0 => fun _ _ => 0
  | d+1 => e d

def unpack (n : Nat) : Ren :=
  interleave (fun d => if d < n then d else n) (fun d => n+(d+1))

theorem same_head (e k : Env F) (ys : List F) (d : Nat) (h : d < ys.length) :
    Cell48.binders e ys d = Cell48.binders k ys d := by
  induction ys generalizing d with
  | nil => contradiction
  | cons y ys ih =>
    cases d with
    | zero => rfl
    | succ d => exact ih d (by simpa using h)

theorem read_tail (e : Env F) (ys : List F) (d : Nat) :
    Cell48.binders e ys (ys.length+d) = e d :=
  funext fun i => funext fun j => Cell48.shifted e ys d i j

theorem unpack_reads (e : Env F) (ys : List F) :
    Reads (unpack ys.length) (Cell48.binders (padding e) ys)
      (Cell48.join (Cell48.binders (fun _ _ _ => 0) ys) e) := by
  apply merge
  · intro d
    dsimp only
    split
    next h => exact same_head _ _ _ _ h
    next h =>
      have t := read_tail (F:=F) (fun _ _ _ => 0) ys (d-ys.length)
      rw [show ys.length + (d-ys.length) = d by omega] at t
      exact (read_tail (padding e) ys 0).trans t.symm
  exact fun d => read_tail (padding e) ys (d+1)

end EH26.Frame.Logic51
