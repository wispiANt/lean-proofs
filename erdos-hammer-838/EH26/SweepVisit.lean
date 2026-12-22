module

public import EH25.SweepReduction
public import EH26.SweepMachine

/-! One sweep of the actual EH25 local game, with its intermediate
array states and sequential decisions, equals a scan of the old word. -/

@[expose] public section
namespace EH26.Sweep
open EH25.SweepOrder EH25.SweepCodes
variable {A D U Z B C S : Type}

def pre (g : Game A Z B C S) (names : List A) (x : C × S) (goal : C × S → Prop) :=
  g.play names (fun c s => goal (c,s)) x.1 x.2

theorem overwrite {X : Type} (c : Nat → X) (i : Nat) (x y : X) :
    put (put c i x) i y = put c i y := by
  funext j
  by_cases h : j = i <;> simp [put,h]

theorem restore {X : Type} (c : Nat → X) (i : Nat) : put c i (c i) = c := by
  funext j
  by_cases h : j = i <;> simp [put,h]

theorem visit_pre (g : Local A U Z B C S) (t : Table A D U) (i : Nat)
    (names : List A) (c : Nat → C) (s : Nat → S)
    (goal : (Nat → C) → (Nat → S) → Prop) :
    (g.many (expand t)).play (names.map fun a => (i,a)) goal c s =
      pre (g.game t.1.1) names (c i,s i) (fun x => goal (put c i x.1) (put s i x.2)) := by
  induction names generalizing c s with
  | nil => simp only [List.map_nil,Game.play,pre,restore]
  | cons a names ih =>
    simp only [List.map_cons,Game.play,ih]
    simp only [pre,Game.play,Local.many,expand,overwrite]
    simp [put]

end EH26.Sweep
