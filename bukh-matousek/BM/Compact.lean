module

public import EH26.TrajectoryModel
public import BM.OneSweep
public import BM.Indices
public import EH26.ValuedLocal

@[expose] public section

namespace BM.Deterministic
open EH26 EH26.Trajectory EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni

def color (_ : Index) : Unit := ()

theorem dense (d : Nat) : Index.painted color := by
  obtain ⟨c,h⟩ := Index.colored (schedule d)
  rwa [show color = c by funext i; exact Subsingleton.elim _ _]

def Model (a : Input) (U : Ultra Trials) (v : Index → Tape (U.Power R)) :=
  Profile (schedule a.dim) (required a) color v

theorem model_iff (a : Input) (U : Ultra Trials) (fine : Fine U) :
    ¬ Original a ↔ ∃ v, Model a U v := by
  rw [original_iff,← unbounded_iff,all_lengths (checklist a)]
  constructor
  · exact fun h => fine.first ((all_lengths (checklist a)).mpr h) color
  · rintro ⟨v,h⟩
    exact Profile.ultra h (checklist a) (dense a.dim)

theorem valued_criterion :
    ∃ U : Ultra Trials, Valued.Laws (Frame.Natural.value (U.Power R)) ∧
      ∀ a : Input, ¬ Original a ↔ ∃ v, Model a U v := by
  obtain ⟨U,h⟩ := Ultra.fine (Trajectory.Task Index)
  exact ⟨U,Valued.first U (Fine.tall h),fun a => model_iff a U h⟩

variable {a : Input} {U : Ultra Trials} {v : Index → Tape (U.Power R)}

theorem Model.same (h : Model a U v) {xs ys : List Index}
    (x : Increasing xs) (y : Increasing ys) (e : xs.length = ys.length) :
    Same (Trajectory.read (xs.map v)) (Trajectory.read (ys.map v)) :=
  Profile.indiscernible (c:=color) h x y (by unfold color; rw [List.map_const',List.map_const',e])

theorem Model.negative (h : Model a U v) (p : Predicate a.dim) (hp : p ∈ a.family)
    (xs : List Index) (inc : Increasing xs) (len : xs.length = p.arity) :
    ¬ (p.body.code (List.finRange p.arity)).holds (ops (U.Power R))
      (Trajectory.read (xs.map v)) :=
  Profile.tests h xs inc (atom p) ⟨p,hp,by simp [len],rfl⟩

end BM.Deterministic
