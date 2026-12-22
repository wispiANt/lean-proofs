module

public import EH26.Assembly75
public import EH26.Distinct74
public import EH26.Good74

/-! Combine generated observations with the winning profile.
The extractor supplies neither a successful build nor a terminal check.
It only has to justify the stage conditions on the result of filling. -/

@[expose] public section
namespace EH26.Frame.Extraction75
open Std Trajectory Cert50 Cert64 Wire72 Records74
open Geo.Words.Game.Translate Geo.Words.Game.Translate.Script EH25.Opt
open EH26.Round72.Assembly Sweep.Scalar.Field.Uni
variable {u : Family} (t : OptionTable u)

def Extracted : Prop :=
  letI := (interpreter t).eq
  let m := (Script.compile t).machine
  let T := Parser70.terminal t
  ∃ (p : Packet) (O : Sweep.Pivot.OrderTable (Order69.Label (p.2.1+1)))
    (V : Free (p.2.1+1) m.schedule),
    Truth70.Valid O ∧ StaticAll (base p) m.schedule (inputs p) T ∧
    (∃ v vs, inputs p = v::vs ∧ FromProfile t v.ans v.row.step) ∧
    ∀ us out, fillAll O (base p) (block p) m.schedule V (inputs p) T = some (us,out) →
      ∃ (y : (base p).pattern.Data) (ok : (base p).pattern.Valid y),
        HoldsAll O (base p) (block p) y (independent p y ok) m.schedule us T

theorem mixed (h : Extracted t) : Decoder72.Mixed t := by
  letI := (interpreter t).eq
  obtain ⟨p,O,V,ord,static,⟨v,vs,eq,σ,real,rows⟩,holds⟩ := h
  have nd : (Script.compile t).machine.last.new.Nodup := (Script.distinct t).2
  obtain ⟨us,out,made,finish⟩ := Records74.coverage t p O ord V static
    ⟨v,vs,eq,terminal_of_realized _ t σ _ _ real nd rows⟩
  exact finish (holds us out made)

theorem complete (extract : ∀ u, ∀ t ∈ alternatives u, Final63.Wins t → Extracted t) :
    Final63.TableComplete Decoder72.parse := by
  rw [Decoder72.coverage]
  intro u hu
  obtain ⟨t,ht,w⟩ := (Final63.marked_iff u).mp hu
  exact ⟨t,ht,mixed t (extract u t ht w)⟩

end EH26.Frame.Extraction75
