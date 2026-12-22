module

public import EH26.TrajectoryRuns

/-! The deterministic last pass supplies the common witness and a
private tuple. Equality uses the raw common coordinates, so no equality
test on the represented objects is needed. -/

@[expose] public section
noncomputable section
namespace EH26.Trajectory.VisitTree.Board
open EH25.SweepOrder EH25.SweepCodes EH26.Sweep.Scalar
open EH26.Sweep.Scalar.Field.Uni

variable {A D U Z B C S W V T F L : Type} [Lean.Grind.Field F] [LT F]
  {p : Spec A D U Z B C S W V} {a : Render p (ops F) T}
  (d : Board a L) (t : Table A D U)

def last : Round L L where
  old := d.alphabet.list
  new := d.alphabet.list
  allA := d.alphabet.all
  allB := d.alphabet.all
  prior := id
  extend := id
  legal _ := rfl
  dummy := d.default
  back := false
  width := a.common.dim + a.privateVal.dim

def slot (x : L) (i : Nat) := d.text x (fun l j => .var (l+1) i j)
def pub (a : Render p (ops F) T) (i : Nat) : Vec Term a.common.dim := Term.fresh _ i
def priv (a : Render p (ops F) T) (i : Nat) : Vec Term a.privateVal.dim :=
  fun j => Term.var 0 i (a.common.dim + j.val)

def equal (a : Render p (ops F) T) :=
  Sentence.all (List.finRange a.common.dim) (fun j => .equal (pub a 0 j) (pub a 1 j))

def single (x : L) :=
  a.unary t.1 (d.label x) (d.slot x 0) (pub a 0) (priv a 0)

def pair (x y : L) :=
  Sentence.both (equal a) (a.binary t.2 t.1.1 t.1.1 (d.label x) (d.label y)
    (d.slot x 0) (d.slot y 1) (pub a 0) (priv a 0) (priv a 1))

inductive Test : List L → Sentence → Prop where
  | one (x : L) : Test [x] (d.single t x)
  | two (x y : L) : Test [x,y] (d.pair t x y)

def common (a : Render p (ops F) T) (v : Tape F) : Vec F a.common.dim := fun i => v 0 i.val
def personal (a : Render p (ops F) T) (v : Tape F) : Vec F a.privateVal.dim :=
  fun i => v 0 (a.common.dim+i.val)
def shared (a : Render p (ops F) T) (v : Tape F) := a.common.unpack (common a v)
def individual (a : Render p (ops F) T) (v : Tape F) := a.privateVal.unpack (personal a v)

theorem single_iff (x : L) (v : Tape F) :
    (d.single t x).holds (ops F) (read [v]) ↔
    p.tests.unary t.1 (d.label x) (d.state x (tail v)) (shared a v) (individual a v) := by
  rw [single,a.unary_ok,slot,d.sound x (tail v) _ _ (by intros; rfl)]
  rfl

theorem equal_iff (a : Render p (ops F) T) (v w : Tape F) :
    (equal a).holds (ops F) (read [v,w]) ↔ common a v = common a w := by
  rw [equal,Sentence.all_iff]
  exact ⟨fun h => funext fun i => h i (fin _ i),fun h i _ => congrFun h i⟩

theorem pair_iff (x y : L) (v w : Tape F) :
    (d.pair t x y).holds (ops F) (read [v,w]) ↔ common a v = common a w ∧
    p.tests.binary t.2 t.1.1 t.1.1 (d.label x) (d.label y) (d.state x (tail v))
      (d.state y (tail w)) (shared a v) (individual a v) (individual a w) := by
  rw [pair,Sentence.holds,equal_iff,a.binary_ok,slot,slot,
    d.sound x (tail v) _ _ (by intros; rfl),d.sound y (tail w) _ _ (by intros; rfl)]
  rfl

def write (w : Vec F a.common.dim) (y : Vec F a.privateVal.dim) : Vec F d.last.width :=
  fun j => if h : j.val < a.common.dim then w ⟨_,h⟩ else
    y ⟨j.val-a.common.dim,by have := j.isLt; change j.val < a.common.dim + a.privateVal.dim at this; omega⟩

theorem written (w : Vec F a.common.dim) (y : Vec F a.privateVal.dim) (v : Tape F) :
    common a (push (pad (d.write w y)) v) = w ∧ personal a (push (pad (d.write w y)) v) = y := by
  constructor
  · funext i
    have h : i.val < d.last.width := Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right ..)
    simp [common,push,pad,h,write,i.isLt]
  · funext i
    have h : a.common.dim + i.val < d.last.width := Nat.add_lt_add_left i.isLt _
    simp [personal,push,pad,h,write,Nat.not_lt.mpr (Nat.le_add_right ..)]

theorem single_code (i : Nat) : (expand t).single i = t.1 := by
  simp [Raw.single,Raw.pair,expand,chrono,slope,code]

theorem pair_code {i j : Nat} (h : i < j) : (expand t).cross i j = t.2 := by
  simp [Raw.cross,Raw.pair,expand,chrono,slope,code,Nat.compare_eq_lt.mpr h,Nat.compare_eq_gt.mpr h]

end EH26.Trajectory.VisitTree.Board
