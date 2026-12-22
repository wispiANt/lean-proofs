module

public import EH26.TrajectoryTree

/-! A record interpreter for intermediate stages of the EH25 game.
The same symbolic saved state works at any chosen row of an environment. -/

@[expose] public section
noncomputable section
namespace EH26.Trajectory.VisitTree
open EH25.SweepOrder EH25.SweepCodes EH26.Sweep EH26.Sweep.Scalar
open EH26.Sweep.Scalar.Field.Uni

variable {A D U Z B C S W V T F L : Type} [Lean.Grind.Field F] [LT F]
  {p : Spec A D U Z B C S W V} (a : Render p (ops F) T)

def advance (g : Game A Z B C S) : (xs : List A) → C → Reply B xs.length → C
  | [], c, _ => c
  | x::xs, c, (b,bs) => advance g xs (g.update x c b) bs

theorem advance_eq (g : Game A Z B C S) (xs : List A) (c : C) (s : S)
    (z : Tree Z B xs.length) (b : Reply B xs.length) :
    (g.follow xs c s z b).1 = advance g xs c b := by
  induction xs generalizing c s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b,bs⟩ := b
    obtain ⟨v,f⟩ := z
    exact ih _ _ (f b) bs

def symbolic (u : U) : (xs : List A) → C → T → (node B xs.length → Vec Term a.move.dim) →
    Reply B xs.length → T
  | [], _, t, _, _ => t
  | x::xs, c, t, z, (b,bs) =>
    symbolic u xs ((p.moves.game u).update x c b) (a.save u x c t (z (.inl ())) b)
      (fun i => z (.inr (b,i))) bs

theorem symbolic_eq (u : U) (xs : List A) (c : C) (t : T) (e : Env F)
    (z : node B xs.length → Vec Term a.move.dim) (b : Reply B xs.length) :
    a.eval e (symbolic a u xs c t z b) = ((p.moves.game u).follow xs c (a.eval e t)
      (render a.move _ (fun i => Term.values (ops F) e (z i))) b).2 := by
  induction xs generalizing c t with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b,bs⟩ := b
    rw [symbolic,ih,a.save_ok]
    rfl

structure Board (L : Type) where
  sched : Schedule L
  alphabet : Enum L
  default : L
  label : L → C
  state : L → Tape F → S
  text : L → Tape Term → T
  sound : ∀ (x : L) (v : Tape F) (z : Tape Term) (e : Env F),
    (∀ i j, (z i j).eval (ops F) e = v i j) → a.eval e (text x z) = state x v

def first (u : U) : Board a Unit where
  sched := .start
  alphabet := ⟨[()],by simp⟩
  default := ()
  label _ := p.moves.startC u
  state _ _ := p.moves.startS u
  text _ _ := a.start u
  sound _ _ _ _ _ := a.init_ok _ _

namespace Board
variable {a} (d : Board a L) (u : U) (xs : List A)

abbrev Out (L B : Type) (xs : List A) := L × Reply B xs.length

def round (back : Bool) : Round L (Out L B xs) where
  old := d.alphabet.list
  new := (d.alphabet.prod (paths a.replies xs.length)).list
  allA := d.alphabet.all
  allB := (d.alphabet.prod (paths a.replies xs.length)).all
  prior := Prod.fst
  extend x := (x,(live p.moves u xs (d.label x)).choose)
  legal _ := rfl
  dummy := (d.default,(live p.moves u xs (d.label d.default)).choose)
  back := back
  width := (cells a.replies xs.length a.move.dim).list.length

def path (b : Out L B xs) := legal p.moves u xs (d.label b.1) b.2
def letter (b : Out L B xs) := advance (p.moves.game u) xs (d.label b.1) (d.path u xs b)

def table {X : Type} (e : Enum B) (n m : Nat) (z : Nat → X) : node B n → Vec X m :=
  fun i j => decode (cells e n m) z (i,j)

def tree (v : Nat → F) := render a.move xs.length (table a.replies xs.length a.move.dim v)

def saved (b : Out L B xs) (v : Tape F) :=
  ((p.moves.game u).follow xs (d.label b.1) (d.state b.1 (tail v))
    (tree (a := a) xs (v 0)) (d.path u xs b)).2

def script (b : Out L B xs) (z : Tape Term) :=
  symbolic a u xs (d.label b.1) (d.text b.1 (tail z))
    (table a.replies xs.length a.move.dim (z 0)) (d.path u xs b)

def after (back : Bool) : Board a (Out L B xs) where
  sched := .play d.sched (d.round u xs back)
  alphabet := d.alphabet.prod (paths a.replies xs.length)
  default := (d.round u xs back).dummy
  label := d.letter u xs
  state := d.saved u xs
  text := d.script u xs
  sound b v z e h := by
    rw [script,symbolic_eq,d.sound b.1 (tail v) (tail z) e (fun i j => h (i+1) j)]
    have f : (fun i => Term.values (ops F) e (table a.replies xs.length a.move.dim (z 0) i)) =
        table a.replies xs.length a.move.dim (v 0) := by
      funext i j
      exact h 0 _
    rw [f]
    rfl

theorem tree_onto (back : Bool) (tr : Tree Z B xs.length) :
    ∃ z : Vec F (d.round u xs back).width, tree (a:=a) xs (pad z) = tr := by
  obtain ⟨f,rfl⟩ := render_onto a.move _ tr
  obtain ⟨z,k⟩ := decode_onto (cells a.replies xs.length a.move.dim) (fun p => f p.1 p.2)
  refine ⟨z,?_⟩
  unfold tree table
  erw [k]

end Board
end EH26.Trajectory.VisitTree
