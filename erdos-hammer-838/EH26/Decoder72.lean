module

public import EH26.Parser72

/-! The final reader. The first entry selects a packet of ordered stages
and the tail encodes the shared order. -/

@[expose] public section
namespace EH26.Frame.Decoder72
open Std Trajectory Cert50 Wire72
open Geo.Words.Game.Translate Geo.Words.Game.Translate.Script EH25.Opt
open Sweep.Scalar.Field.Uni Tail Joint
open R (rat)
variable {u : Family} (t : OptionTable u)

def parse : Search57.Parser Nat := fun _ q xs =>
  match xs with
  | [] => none
  | i::ns => Parser72.read q.1 (packets.atIndex i) (OrderWire71.decode ns)

def estimate := Run60.estimate parse

def Mixed : Prop := ∃ p o d, Parser72.read t p o = some d ∧ ∃ x, d.Accepts x

abbrev Covered := Mixed t

theorem accepts (q : Proposal u) : Final.Accepts parse q ↔ Covered q.1 := by
  constructor
  · rintro ⟨_|⟨i,ns⟩,d,h,a⟩
    · contradiction
    · exact ⟨_,_,d,h,a⟩
  · rintro ⟨p,o,d,h,a⟩
    obtain ⟨i,rfl⟩ := Wire72.full p
    obtain ⟨ns,rfl⟩ := OrderWire71.full o
    exact ⟨i::ns,d,h,a⟩

theorem wins (h : Covered t) : Final63.Wins t := by
  obtain ⟨p,o,d,eq,x,hx⟩ := h
  exact Parser72.wins t p o eq x hx

theorem sound : Final63.TableSound parse :=
  fun _ q _ h => wins q.1 ((accepts q).mp h)

theorem coverage : Final63.TableComplete parse ↔
    ∀ u, Geo.Words.Game.Marked u → ∃ t ∈ alternatives u, Covered t := by
  constructor
  · intro h u hu
    obtain ⟨q,hq,a⟩ := h.family u hu
    exact ⟨q.1,((proposals_iff q.1 q.2).mp hq).1,(accepts q).mp a⟩
  · intro h u t ht w
    obtain ⟨b,hb,c⟩ := h u ((Final63.marked_iff u).mpr ⟨t,ht,w⟩)
    obtain ⟨xs,m⟩ := Final63.exists_sheet hb (wins b c)
    exact ⟨_,m,(accepts (b,xs)).mpr c⟩

theorem returned {k fuel : Nat} {z : Rat} (ok : estimate k fuel = some z) :
    rat z - rat (unitAt k)/2 < Joint.coefficient ∧
      Joint.coefficient < rat z + rat (unitAt k)/2 :=
  Budget70.returned sound ok

end EH26.Frame.Decoder72
