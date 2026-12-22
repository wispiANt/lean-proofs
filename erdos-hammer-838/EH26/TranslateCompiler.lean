module

public import EH26.TranslateSync

/-! Use compactness on a possibly non-dense image coloring, then pull
the result back to the prescribed dense coloring. This avoids any need
for the two normalizations to agree on invalid histories. -/

@[expose] public section
noncomputable section
namespace EH26.Geo.Words.Game.Translate.Script
open EH26.Trajectory EH26.Sweep EH26.Sweep.Scalar
open EH25.SweepOrder EH25.SweepCodes EH25.Opt
open Trajectory.VisitTree (node paths cells)
open Field.Uni (R)
variable {u : Family}

open EH26.Frame.Linear
variable {L K : Type} {U : Ultra Trials}

theorem transfer {s : Trajectory.Schedule L} {t : Trajectory.Schedule K}
    {T : EndTest L} {V : EndTest K} {f : L → K} (h : Fine U)
    (pull : Pull (U.Power R) s t f) (checks : Checklist T)
    (tests : ∀ xs q, T xs q → V (xs.map f) q)
    (win : Unbounded t R V) : Unbounded s R T := by
  obtain ⟨c,k⟩ := Index.colored s
  obtain ⟨v,p⟩ := h.first win (f ∘ c)
  exact (all_lengths checks).mpr ((pull.profile tests p).ultra checks k)

def Output.winning (o : Output u) (t : OptionTable u) :=
  Unbounded o.machine.schedule R (o.machine.Test t)

def Original (o : VisitTree.Target (rendering u)) (t : OptionTable u) :=
  Unbounded o.schedule R (o.board.Test t)

theorem simulation (h : Fine U) (t : OptionTable u) (ks : List Nat)
    (m : Machine u L) (d : VisitTree.Board (rendering u) K) (s : Sync (U.Power R) m d) :
    (finish t m ks).winning t ↔ Original (d.finish (nodes u) t ks) t := by
  induction ks generalizing L K with
  | nil =>
    have p : Pull (U.Power R) m.schedule (.play d.sched d.last) s.f :=
      s.pull.step _ (fun _ => rfl) rfl rfl
    have q : Pull (U.Power R) (.play d.sched d.last) m.schedule s.g :=
      s.push.step _ (fun _ => rfl) rfl rfl
    exact ⟨transfer h q (d.checklist t) (s.g_test t),
      transfer h p (m.checklist t) (s.f_test t)⟩
  | cons k ks ih =>
    rw [finish,VisitTree.Board.finish]
    exact ih _ _ (s.after _ _ _)

theorem winning_iff (t : OptionTable u) :
    (compile t).winning t ↔ (spec u).sweepWin (nodes u) t := by
  letI : Inhabited (Move u R) := ⟨fun _ _ => 0⟩
  obtain ⟨v,h⟩ := Ultra.fine (Trajectory.Task Index)
  let g := VisitTree.compile (rendering u) (nodes u) t
  have e : (compile t).winning t ↔ Original g t :=
    simulation h t _ _ _ (start u t.1.1 _)
  rw [e,Original,all_lengths (g.board.checklist t)]
  constructor
  · intro w n _
    exact (VisitTree.compile_iff (rendering u) (nodes u) t n).mp (w n)
  · intro w n
    by_cases hn : 0 < n
    · exact (VisitTree.compile_iff (rendering u) (nodes u) t n).mpr (w n hn)
    · apply (all_lengths (g.board.checklist t)).mp
      exact fun i => ⟨i+1,Nat.le_succ _,(VisitTree.compile_iff (rendering u) (nodes u) t _).mpr
        (w _ (Nat.succ_pos _))⟩

def Output.admits (o : Output u) (t : OptionTable u) (U : Ultra Trials) :=
  ∃ c : Index → o.Color, Index.painted c ∧
    ∃ v : Index → Tape (Scalar U), Profile o.machine.schedule (o.machine.Test t) c v

theorem admits_iff (h : Fine U) (t : OptionTable u) :
    (compile t).admits t U ↔ (presentation u).admits U t := by
  letI : Inhabited (Move u R) := ⟨fun _ _ => 0⟩
  have k : (spec u).sweepWin (nodes u) t ↔ (presentation u).admits U t :=
    in_model h (rendering u) (nodes u) t
  rw [← k,← winning_iff]
  let o := compile t
  constructor
  · rintro ⟨c,k,v,p⟩
    exact (h.criterion (o.machine.checklist t) k).mpr ⟨v,p⟩
  · intro w
    obtain ⟨c,k⟩ := Index.colored o.machine.schedule
    exact ⟨c,k,(h.criterion (o.machine.checklist t) k).mp w⟩

theorem criterion (h : Fine U) (u : Family) :
    Marked u ↔ ∃ t ∈ alternatives u, (compile t).admits t U := by
  rw [Translate.criterion h,alternatives_eq]
  exact exists_congr fun t => and_congr_right fun _ => (admits_iff h t).symm

end EH26.Geo.Words.Game.Translate.Script
