module

public import EH26.Budget70
public import EH26.Run72Sound

/-! Test the actual last answer. The public schedule and the certificate
chain can have different lengths. -/

@[expose] public section
namespace EH26.Frame.Parser72
open Std Trajectory Cert50 Cert64 Wire72 Describe60
open Geo.Words.Game.Translate Geo.Words.Game.Translate.Script EH25.Opt
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
set_option maxHeartbeats 5000000
variable {u : Family} {B : Type} [DecidableEq B] {a : Nat}
  (t : OptionTable u) (m : Machine u B) (b : Base) (l : Block b.rows b.cols)
  (O : Sweep.Pivot.OrderTable (Order69.Label a)) (T : Tests)
  (v : Stage a) (vs : List (Stage a))

def finish : Option (Search57.Description Nat) :=
  match Run72.build O b l m.schedule (v::vs) T with
  | none => none
  | some out =>
    if End66.answerCheck m t v.ans v.row.step T then
      some (Batch69.batch b (steps (v::vs)) T out.parts).description
    else none

open scoped Classical
theorem finish_win (ord : Truth70.Valid O) (mem : l ∈ b.lists)
    {y : Search57.Description Nat} (eq : finish t m b l O T v vs = some y)
    (x : y.base.Data) (acc : y.Accepts x) : Unbounded m.schedule R (m.Test t) := by
  unfold finish at eq
  split at eq
  · contradiction
  rename_i out built
  split at eq
  · rename_i last
    cases Option.some.inj eq
    intro r
    have hn : 0 < r+1 := Nat.zero_lt_succ _
    let div := field_divisible (J:=Nat) (K:=R)
    obtain ⟨route,_,checks⟩ := Run72.chain O ord b l m.schedule (v::vs) T out built x mem acc
      Assemble.model div _ hn (acc.1.2.1 l mem)
    have reach := Aux71.Route.reaches Assemble.model hn div route Assemble.fine checks
    simp only [Machine.schedule,Run72.build] at built
    obtain ⟨q,_,next⟩ := Option.bind_eq_some_iff.mp built
    have pos := @Run72.positive a B B (Table66.priorEq m.last) _ O b l m.sched m.last v T q out next
    have flat := Chain65.flatten Assemble.model _ div hn checks pos
    rw [funext (@Run72.signs a B B (Table66.priorEq m.last) _ O b l m.sched m.last v T q out next)] at flat
    refine ⟨r+1,by omega,Pass62.real (m.checklist t) (Chain65.finish m.schedule Assemble.model
      T (m.Test t) _ _ ⟨End66.answerSize m v.ans v.row.step T,flat,?_⟩ reach)⟩
    intro cs ts _ hs p hp
    exact End66.evaluate_ok Assemble.model _ _ p (Trajectory.read ts) hs
      (End66.answerCheck_ok m t v.ans v.row.step T last cs p (((m.checklist t).covers cs p).mpr hp))
  · contradiction

def read (p : Packet) (o : Sweep.Pivot.OrderTable (Order69.Label (p.2.1+1))) :
    Option (Search57.Description Nat) :=
  letI := (interpreter t).eq
  if OrderWire71.check o then
    match inputs p with
    | [] => none
    | w::ws => finish t (Script.compile t).machine (base p) (block p) o (Parser70.terminal t) w ws
  else none

theorem wins (p : Packet) (o : Sweep.Pivot.OrderTable (Order69.Label (p.2.1+1)))
    {y : Search57.Description Nat} (eq : read t p o = some y)
    (x : y.base.Data) (acc : y.Accepts x) : Final63.Wins t := by
  letI := (interpreter t).eq
  unfold read at eq
  split at eq
  · rename_i valid
    split at eq
    · contradiction
    · exact finish_win t (Script.compile t).machine (base p) (block p) o
        (Parser70.terminal t) _ _ ((OrderWire71.checked o).mp valid) List.mem_cons_self eq x acc
  · contradiction

end EH26.Frame.Parser72
