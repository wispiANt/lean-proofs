module

public import EH26.TranslateScriptSound

/-! A compiler that depends only on finite data. The color type extends
by a tuple of child digits at each pass. Entries can be read through
the schedule's finite alphabets and post-pass projection maps. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Translate.Script
open EH26.Trajectory EH26.Sweep EH26.Sweep.Scalar
open EH25.SweepOrder EH25.SweepCodes EH25.Opt
open Trajectory.VisitTree (node paths cells)
open Field.Uni (R)
variable {u : Family}

variable {L : Type}

structure Machine (u : Family) (L : Type) where
  sched : Trajectory.Schedule L
  letters : Sweep.Enum L
  default : L
  label : L → Record u
  text : L → Tape Term → Saved u Term

def initial (u : Family) : Machine u Unit where
  sched := .start
  letters := ⟨[()],by simp⟩
  default := ()
  label _ _ _ := true
  text _ _ _ _ _ := .int 0

def blankPath : (xs : List (Node u)) → Path u xs
  | [] => ()
  | _::xs => (0,blankPath xs)

abbrev Out (L : Type) (xs : List (Node u)) := L × Path u xs

namespace Machine
variable (m : Machine u L) (l : Label u) (xs : List (Node u)) (back : Bool)

def round : Round L (Out L xs) where
  old := m.letters.list
  new := (m.letters.prod (paths (alphabet u) xs.length)).list
  allA := m.letters.all
  allB := (m.letters.prod (paths (alphabet u) xs.length)).all
  prior := Prod.fst
  extend x := (x,blankPath xs)
  legal _ := rfl
  dummy := (m.default,blankPath xs)
  back := back
  width := (cells (alphabet u) xs.length (dim u)).list.length

def used (b : Out L xs) := normalize l xs (m.label b.1) b.2

def after : Machine u (Out L xs) where
  sched := .play m.sched (m.round xs back)
  letters := m.letters.prod (paths (alphabet u) xs.length)
  default := (m.default,blankPath xs)
  label b := advance l xs (m.label b.1) (m.used l xs b)
  text b z := symbolic xs (m.text b.1 (fun i => z (i+1)))
    (atNode xs.length (z 0)) (m.used l xs b)

variable (t : OptionTable u)

def step (k : Nat) :=
  m.after t.1.1 (members (nodes u) (chrono t) k) (!forwards (nodes u) (chrono t) k)

def last : Round L L where
  old := m.letters.list
  new := m.letters.list
  allA := m.letters.all
  allB := m.letters.all
  prior := id
  extend := id
  legal _ := rfl
  dummy := m.default
  back := false
  width := 2 + u.types.length*2

def schedule := Trajectory.Schedule.play m.sched m.last

def pub (i : Nat) := Term.fresh 2 i
def priv (u : Family) (i : Nat) : Vec Term (u.types.length*2) :=
  fun j => .var 0 i (2+j.val)

def one (x : L) : Sentence :=
  Translate.test t.1 (m.label x) (m.text x (fun d j => .var (d+1) 0 j))
    (pub 0) (unpack (priv u 0))

def two (t : OptionTable u) : Sentence :=
  .both (.all (List.finRange 2) (fun j => .equal (pub 0 j) (pub 1 j)))
    (.both (cross t.2.1.2 (unpack (priv u 0)) (unpack (priv u 1)))
      (cross t.2.2.2 (unpack (priv u 1)) (unpack (priv u 0))))

def checks : List L → List Sentence
  | [x] => [m.one t x]
  | [_,_] => [two t]
  | _ => []

inductive Test : List L → Sentence → Prop where
  | one (x : L) : Test [x] (m.one t x)
  | two (x y : L) : Test [x,y] (two t)

def checklist : Checklist (m.Test t) where
  checks := m.checks t
  covers w p := by
    constructor
    · intro h
      match w with
      | [] | _::_::_::_ => contradiction
      | [x] => simp only [checks,List.mem_singleton] at h; subst p; exact .one x
      | [x,y] => simp only [checks,List.mem_singleton] at h; subst p; exact .two x y
    · intro h; cases h <;> exact List.mem_singleton.mpr rfl

end Machine

structure Output (u : Family) where
  Color : Type
  machine : Machine u Color

def finish (t : OptionTable u) : {L : Type} → Machine u L → List Nat → Output u
  | L, m, [] => ⟨L,m⟩
  | _, m, k::ks => finish t (m.step t k) ks

def compile (t : OptionTable u) := finish t (initial u) (List.range (nodes u).length)

end EH26.Geo.Words.Game.Translate.Script
