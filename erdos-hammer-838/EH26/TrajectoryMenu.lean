module

public import EH26.TrajectoryGame

/-! Compile all tests of a fragment before choosing the game length.
Actual squares of the table may then use the entire earlier play. -/

@[expose] public section
noncomputable section
namespace EH26.Trajectory
open EH25.SweepPhysical EH25.SweepOnline EH26.Sweep.Scalar
open EH26.Sweep.Scalar.Field.Uni
open scoped Classical

theorem map_split {X Y : Type} {f : X → Y} {ps fs : List Y} {a : Y} {xs : List X}
    (h : (ps ++ a::fs).Sublist (xs.map f)) :
    ∃ us b vs, (us ++ b::vs).Sublist xs ∧ us.map f = ps ∧ f b = a ∧ vs.map f = fs := by
  obtain ⟨ys,s,e⟩ := List.sublist_map_iff.mp h
  obtain ⟨us,rs,rfl,q,r⟩ := List.map_eq_append_iff.mp e.symm
  obtain ⟨b,vs,rfl,t,z⟩ := List.map_eq_cons_iff.mp r
  exact ⟨_,_,_,s,q,t,z⟩

abbrev Query (D : Fragment) := {p : Sentence // p ∈ D.formulas}

namespace Round
variable {A B F Y : Type} (l : Round A B) (D : Fragment)
    [Lean.Grind.Field F] [LT F]

def grid : Grid A B (Query D) :=
  ⟨D.arity,l.old,l.new,D.formulas.attach,l.allA,l.allB,fun p => List.mem_attach _ p⟩

def stage (F : Type) :=
  (l.grid D).stage Nat (l.Trace F) (Vec F l.width) Bool l.prior l.extend l.legal
    l.back l.dummy [false,true] false (by intro b; cases b <;> simp)

def castPolicy (pol : l.Policy F) : (l.stage D F).Policy :=
  ⟨pol.start,pol.propose,pol.save⟩

omit [Lean.Grind.Field F] [LT F] in
theorem records_eq (ts : l.Trace F) : (l.stage D F).records ts = l.records ts := by
  funext p
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [Stage.records,records,ih]; rfl

variable (v : Nat → Tape F) (i : Input Y Nat A)

def proposal (x : Y × Vec F l.width) : Tape F := push (pad x.2) (v (i.point x.1))

def test : Grid.Test Y (Vec F l.width) B (Query D) Bool :=
  fun p ps a fs => decide (p.val.holds (ops F) (read
    (ps.map (fun x => l.proposal v i x.1) ++ l.proposal v i a ::
      fs.map (fun x => push (fun _ => 0) (v (i.point x))))))

variable (r : Nat → A) (pol : l.Policy F)
abbrev Output (F Y : Type) := (l.stage D F).Out Y

def sampleEntry (x : l.Output D F Y) : LogEntry B F :=
  (x.2,l.proposal v i (((l.field r pol).observe i x).1))

theorem observed (p : Query D) (ps : List (l.Output D F Y)) (a : l.Output D F Y)
    (fs : List (l.Output D F Y)) :
    l.test D v i p (ps.map ((l.field r pol).observe i)) ((l.field r pol).observe i a).1
      (fs.map ((l.field r pol).old i)) =
    decide (p.val.holds (ops F) (snapshot
      (ps.map (l.sampleEntry D v i r pol)) (l.sampleEntry D v i r pol a)
      (fs.map (l.sampleEntry D v i r pol)))) := by
  unfold test snapshot
  erw [List.map_map,List.map_map,List.map_map,List.map_map]
  rfl

theorem current (xs : List (l.Output D F Y))
    (h : (l.field r pol).Coherent i ((l.grid D).menu (l.test D v i)) (orient l.back xs)) :
    Current D l (xs.map (l.sampleEntry D v i r pol)) := by
  intro ps a fs qs b gs s t hp hf m p mem
  rw [← orient_map] at s t
  obtain ⟨us,x,vs,sub,rfl,rfl,rfl⟩ := map_split s
  obtain ⟨ws,y,zs,sub',rfl,rfl,rfl⟩ := map_split t
  have eq := (l.grid D).compare_all (l.field r pol) i (l.test D v i)
    _ h ⟨p,mem⟩ us ws x y vs zs sub sub' (by simpa using! hp) (by simpa using! hf)
    (by simpa only [List.map_map] using! m.1) m.2.1
    (by simpa only [List.map_map] using! m.2.2)
  erw [l.observed,l.observed] at eq
  rw [decide_eq_decide] at eq
  exact eq

end Round
end EH26.Trajectory
