module

public import EH26.AssembleSparse

/-! A sufficient coverage criterion. The successful stage counts can
be arbitrarily sparse and unknown, and only screened families of at
most k types enter the criterion. -/

@[expose] public section
namespace EH26.Cofinal
open EH25.Opt Erdos838.Core EH26.Geo.Words.Game EH26.Tail

/-- The search need only cover families that can beat the proved
incumbent while retaining the extraction entropy threshold. -/
def Competitive (a : Family) :=
  ∃ z s : Rat, 0 < z ∧ z ≤ 1/2 ∧ 4/5 ≤ s ∧ Price a z s

def Frequent (yes : Test) : Prop :=
  ∀ N, ∃ k ≥ N, ∀ a ∈ Speed.families Speed.screened k, Marked a → Competitive a → Seen yes a

end EH26.Cofinal
