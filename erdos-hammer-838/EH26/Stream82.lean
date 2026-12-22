module

public import EH26.Extraction75
public import EH26.Flat82

@[expose] public section
namespace EH26.Flat82
open EH25.Opt (Code Family cap)
open EH26.Cofinal EH26.Tail EH26.Joint EH26.Geo.Words.Game EH26.Sweep.Scalar.Field.Uni
open EH26.Frame
open Geo.Words.Game.Translate Geo.Words.Game.Translate.Script
open R (rat)
open R.Enum.Code (Codec)

/-! ## 3. Flat families alone, and together with `Decoder72` -/

/-- An accepted flat family bounds the coefficient above, with no hypothesis. -/
theorem upper_bound {y : Rat} (h : Bound FlatFamily y) : Joint.coefficient ≤ rat y := by
  apply Joint.coefficient_upper
  refine Cofinal.Bound.sound ?_
  obtain ⟨pos,k,b,a,m,w,rest⟩ := h
  exact ⟨pos,k,b,a,m,marked (legal_all m) w,rest⟩

end EH26.Flat82
