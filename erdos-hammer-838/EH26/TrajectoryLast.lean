module

public import EH26.TrajectoryTerminal

/-! The deterministic pass has an explicit policy and can always
be played to completion. -/

@[expose] public section
noncomputable section
namespace EH26.Trajectory.VisitTree.Board
open EH25.SweepOrder EH25.SweepCodes EH26.Sweep.Scalar
open EH26.Sweep.Scalar.Field.Uni EH25.SweepPhysical

variable {A D U Z B C S W V T F L : Type} [Lean.Grind.Field F] [LT F]
  {p : Spec A D U Z B C S W V} {a : Render p (ops F) T}
  (d : Board a L) (t : Table A D U) (n : Nat) (r : Nat → L) (v : Nat → Tape F)

def announce (z : Nat → Vec F d.last.width) : d.last.Policy F :=
  ⟨[],fun _ i => z i,fun h _ _ _ => h⟩

theorem replies (pol : d.last.Policy F) (ts : d.last.Trace F) (is : List Nat)
    (h : (d.last.field r pol).Played pol.start is ts) :
    ∀ x ∈ ts, x.reply = r x.pos ∧ ∃ s, x.move = pol.propose s x.pos := by
  generalize pol.start = g at h
  induction h with
  | done => simp
  | @visit g i is b ts e _ ih =>
    intro x m
    rcases List.mem_cons.mp m with rfl|k
    · exact ⟨e,g,rfl⟩
    exact ih x k

theorem end_eq : (p.tests.goal n (expand t) (d.codes r) (d.states r v)) ↔
    d.last.predecessor (List.range n) (terminal (d.Test t) (List.range n)) r v := by
  constructor
  · intro h
    obtain ⟨z,w⟩ := d.final_word t n r v h
    refine ⟨d.announce z,fun ts k => ?_⟩
    have run : (d.last.field r (d.announce z)).Played _ (List.range n) ts := k
    have e : (List.range n).map (logged (d.last.records ts) (d.last.update v ts)) =
        (List.range n).map (logged r (fun i => push (pad (z i)) (v i))) := by
      apply List.map_congr_left
      intro i hi
      obtain ⟨e,_,m⟩ := d.replies r (d.announce z) ts _ run _
        (d.last.at_position r run List.nodup_range i hi)
      change d.last.moves ts i = z i at m
      exact Prod.ext e (by simp only [logged,Round.update,m])
    unfold terminal
    rw [e]
    exact w
  · rintro ⟨pol,w⟩
    obtain ⟨ts,run⟩ := (d.last.field r pol).fill pol.start (List.range n)
    have k := d.decode_word t n _ _ (w ts run)
    have e (i) (hi : i ∈ List.range n) : d.last.records ts i = r i :=
      (d.replies r pol ts _ run _ (d.last.at_position r run List.nodup_range i hi)).1
    exact (stable_goal t n _ _ _ _ (fun i hi => congrArg d.label (e i hi))
      (fun i hi => congrArg (fun x => d.state x (v i)) (e i hi))).mp k

end EH26.Trajectory.VisitTree.Board
