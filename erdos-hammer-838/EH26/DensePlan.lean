module

public import EH26.DenseRegister

/-! Construct the common register for any family of simulation laws.
The law can depend on the ordinary entrance string. None of the
realized enriched samples or their pruning decisions enters this plan. -/

@[expose] public section
noncomputable section
namespace EH26.Dense
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry Laws Laws.Source
open Geo.Words.Game Geo.Words.Game.Marker
open EH25.Opt (cap)

variable {k d G Z C : Nat} {hz : 0 < Z} {ρ : Rat}

structure Blueprint (S : Band.Source k d) (G : Nat) (hz : 0 < Z) where
  U : Cells.Scheme (schedule k Z hz).clock k G
  large : U.K ≤ Laws.scale U.K (cap k) ((k-1)*Z) d
  positive : 0 < Laws.scale U.K (cap k) ((k-1)*Z) d
  law : Nat → List Nat → Dist (Cells.Packet (schedule k Z hz).clock k G)

end EH26.Dense
