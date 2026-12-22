module

public import EH26.Decoder72
public import EH26.Local72

/-! A target for witness extraction with no numerical packet index,
serialized search, or global query conjunction in its statement. -/

@[expose] public section
namespace EH26.Frame.Local72
open Std Trajectory Cert50 Cert64 Wire72
open Geo.Words.Game.Translate Geo.Words.Game.Translate.Script EH25.Opt
variable {u : Family} (t : OptionTable u)

def Witness (p : Packet) (o : Sweep.Pivot.OrderTable (Order69.Label (p.2.1+1))) : Prop :=
  letI := (interpreter t).eq
  let m := (Script.compile t).machine
  let T := Parser70.terminal t
  Truth70.Valid o ∧ ∃ v vs, inputs p = v::vs ∧
    ∃ out, Run72.build o (base p) (block p) m.schedule (v::vs) T = some out ∧
      End66.answerCheck m t v.ans v.row.step T = true ∧
      ∃ y, (base p).pattern.Valid y ∧ ∀ part ∈ out.parts, Good (base p) y part

theorem mixed_iff : Decoder72.Mixed t ↔ ∃ p o, Witness t p o := by
  letI := (interpreter t).eq
  apply exists_congr
  intro p
  apply exists_congr
  intro o
  unfold Parser72.read Witness
  cases order : OrderWire71.check o with
  | false =>
    have h : ¬Truth70.Valid o := by rw [← OrderWire71.checked,order]; decide
    simp [h]
  | true =>
    have h := (OrderWire71.checked o).mp order
    cases e : inputs p with
    | nil => simp
    | cons v vs =>
      simp only [h,true_and,if_true,List.cons.injEq]
      simpa [and_assoc] using finish_iff (base p) t (Script.compile t).machine (block p) o
        (Parser70.terminal t) v vs

end EH26.Frame.Local72
