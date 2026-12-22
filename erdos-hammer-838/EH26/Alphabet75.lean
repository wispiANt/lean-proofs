module

public import EH26.Distinct74

/-! A private sweep uses the older alphabet `old` as its new one, so
Fixed67.checked requires `old` to be listed without repetition as well.
Distinct74 covers `new`. In the compiled schedule both lists never repeat. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Translate.Script
open EH26.Trajectory EH26.Sweep EH25.SweepOrder EH25.SweepCodes EH25.Opt
open Trajectory.VisitTree (paths)

def DistinctAll : {A : Type} → Schedule A → Prop
  | _, .start => True
  | _, .play s z => DistinctAll s ∧ z.old.Nodup ∧ z.new.Nodup

variable {u : Family} (t : OptionTable u)

theorem finish_distinct_all (ks : List Nat) : ∀ {L : Type} (m : Machine u L),
    m.letters.list.Nodup → DistinctAll m.sched →
    (finish t m ks).machine.letters.list.Nodup ∧ DistinctAll (finish t m ks).machine.sched := by
  induction ks with
  | nil => exact fun _ h k => ⟨h,k⟩
  | cons k ks ih =>
    intro L m h d
    have next := product_nodup h (paths_nodup (alphabet u) (finRange_nodup _)
      (members (nodes u) (chrono t) k).length)
    exact ih (m.step t k) next ⟨d,h,next⟩

theorem distinct_all : DistinctAll (compile t).machine.schedule := by
  obtain ⟨h,d⟩ := finish_distinct_all t (List.range (nodes u).length) (initial u)
    (by simp [initial]) trivial
  exact ⟨d,h,h⟩

end EH26.Geo.Words.Game.Translate.Script
