module

public import EH26.ExtractPrune

/-! Preserve partition masses after collapsing decisions in the uncharged
interval. The old observations are still defined on the deleted leaves.
The block names only need to agree on survivors. -/

@[expose] public section
namespace EH26.Extract
open Erdos838.Core EH25.Opt

theorem rank_eq {u v : Option Nat} : Code.rank u = Code.rank v ↔ u = v := by
  cases u <;> cases v <;> simp [Code.rank]

end EH26.Extract
