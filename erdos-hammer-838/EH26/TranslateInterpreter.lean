module

public import EH26.TranslateAtoms

/-! Keep decidable equality at every intermediate record type. This
lets a concrete table run the scalar predecessor algorithm on demand. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Translate.Script
open EH26.Trajectory EH26.Sweep EH26.Sweep.Scalar
open EH25.SweepOrder EH25.SweepCodes EH25.Opt
open Trajectory.VisitTree (node paths cells)
open Field.Uni (R)
variable {u : Family}

open EH25.SweepOnline
variable {L K : Type}

def run [DecidableEq L] (l : Round L K) (f : Trajectory.Rule K) (ps : List K) :
    List L → Sentence
  | [] => Subst.apply (Subst.flip l.back ps.length) (f (EH25.SweepOnline.orient l.back ps))
  | a::xs => .ex 1 l.width (.all l.new fun b =>
    if l.prior b = a then
      Subst.apply (Subst.change ps.length) (run l f (ps ++ [b]) xs)
    else .truth true)

def wp [DecidableEq L] (l : Round L K) (f : Trajectory.Rule K) : Trajectory.Rule L :=
  fun xs => Subst.apply (Subst.flip l.back xs.length)
    (Subst.apply Subst.shift (run l f [] (EH25.SweepOnline.orient l.back xs)))

theorem run_eq [DecidableEq L] (l : Round L K) (f : Trajectory.Rule K) (ps : List K)
    (xs : List L) : run l f ps xs = l.run f ps xs := by
  induction xs generalizing ps with
  | nil => rfl
  | cons a xs ih =>
    rw [run,Round.run]
    apply congrArg (Sentence.ex 1 l.width)
    apply congrArg (Sentence.all l.new)
    funext b
    by_cases e : l.prior b = a
    · rw [if_pos e,if_pos e,ih]
    · rw [if_neg e,if_neg e]

theorem wp_eq [DecidableEq L] (l : Round L K) (f : Trajectory.Rule K) : wp l f = l.wp f := by
  funext xs
  simp only [wp,Round.wp,run_eq]

structure Interpreter (s : Trajectory.Schedule L) where
  eq : DecidableEq L
  build : Nat → Trajectory.Rule L → Sentence
  valid : ∀ n f, build n f = formula n s f

def Interpreter.start : Interpreter .start where
  eq := inferInstanceAs (DecidableEq Unit)
  build n f := f (List.replicate n ())
  valid _ _ := rfl

def Interpreter.add {s : Trajectory.Schedule L} (it : Interpreter s)
    (l : Round L K) [DecidableEq K] : Interpreter (.play s l) where
  eq := inferInstance
  build n f := @it.build n (@wp _ _ it.eq l f)
  valid n f := by
    letI := it.eq
    rw [it.valid,wp_eq,formula]

def pathEq : (xs : List (Node u)) → DecidableEq (Path u xs)
  | [] => inferInstanceAs (DecidableEq Unit)
  | _::xs =>
    letI := pathEq xs
    inferInstanceAs (DecidableEq (Bit u × Path u xs))

def interpret (t : OptionTable u) :
    {L : Type} → (m : Machine u L) → Interpreter m.sched → (ks : List Nat) →
      Interpreter (finish t m ks).machine.schedule
  | _, m, it, [] =>
    letI := it.eq
    it.add m.last
  | _, m, it, k::ks =>
    let xs := members (nodes u) (chrono t) k
    letI := it.eq
    letI := pathEq xs
    let r := m.round xs (!forwards (nodes u) (chrono t) k)
    interpret t (m.step t k) (it.add r) ks

def interpreter (t : OptionTable u) : Interpreter (compile t).machine.schedule :=
  interpret t (initial u) Interpreter.start _

end EH26.Geo.Words.Game.Translate.Script
