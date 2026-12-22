module

public import EH26.Game81
public import EH26.Mixed81

/-! The packet of a winning strategy with mixed signs. The construction
uses `every_stage_mixed` to retain the mixed rows needed for pivot sides
and word reports. -/

@[expose] public section
set_option maxHeartbeats 2000000
noncomputable section
namespace EH26.Frame.Plan81
open Std Trajectory Cert50 Natural Linear Free80 Cert64 Truth67 Run70 Wire72 Test69
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open R.Enum (Block)
open Records74 (StaticAll fillAll KeptAll Ready)
open Records75 (Embeds)
open Terminal77 (row)

variable {C : Type} [DecidableEq C] {L : Line C}

/-- **The packet of a schedule, with mixed rows.** `Chain.packet` with
`MixedSigns` for the own columns of all passes. -/
theorem Chain.packet_mixed (cs : List C) (full : ∀ b, b ∈ cs) {Y : Type} [DecidableEq Y]
    {s : Schedule Y} {e : Embeds C Y} {T : Tests} (ch : Chain L s e T) (a : Nat)
    (large : ch.labels cs ≤ a) :
    ∃ (o : EH26.Sweep.Pivot.OrderTable (Order69.Label a)) (d : Nat) (x : Matrix R 1 (d+1))
      (l : Block 1 (d+1)) (h : R.Enum.Independent x l) (σ : Slot s → Src C a),
      Truth70.Valid o ∧
      (∀ j, (σ j).graph = (ch.supply j).graph ∧
        Free80.Fits (σ j).menu (ch.supply j).new.common.length (ch.supply j).width) ∧
      MixedSigns o l x h L.c (ownSides ch.supply) (fun j => (σ j).menu) ∧
      ∀ (b : Base) (K : Block b.rows b.cols) (O : EH26.Sweep.Pivot.OrderTable (Order69.Label a)),
        Wide b s →
        StaticAll b s (ch.stages σ) T ∧ Loads s e (ch.stages σ) (ch.srcs cs full σ) T ∧
        ∃ V us out, fillAll O b K s V (ch.stages σ) T = some (us,out) ∧
          Run72.build O b K s us T = some out ∧ Ready out.top T ∧ KeptAll (ch.stages σ) us ∧
          AllCarry o l x h s e us (ch.own σ) T := by
  obtain ⟨o,d,x,l,h,σ,valid,fits,mixed,every⟩ := every_stage_mixed (a:=a) L.paint cs full
    (slotList s) (slotList_nodup s) (slotList_all s) ch.supply large
  have signs := mixed.signs
  refine ⟨o,d,x,l,h,σ,valid,fits,mixed,fun b K O small => ?_⟩
  have static := ch.static σ b small fun j => (fits j).2
  have loads := ch.loads cs full σ fun j => (fits j).1
  obtain ⟨V,us,out,made,built,ready,kept,carry⟩ := every b K O Y s e _ _ T static loads
    ((ch.reads cs full σ).mono (fun _ _ => .inr) _ _ _ _)
  exact ⟨static,loads,V,us,out,made,built,ready,kept,
    (ch.alike cs full σ (fun j => (fits j).2) fun j => signs_match signs j _ (fits j).2).carry carry⟩

end EH26.Frame.Plan81
