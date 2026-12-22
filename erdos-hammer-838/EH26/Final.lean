module

public import EH26.End62
public import EH26.Run60

/-! The estimator target. The two directions are separate so a parser
that rejects every input cannot pass the completeness check by default. -/

@[expose] public section
namespace EH26
open Geo.Words.Game Frame.Search57 Trajectory Translate.Script
open EH25.Opt Sweep.Scalar.Field.Uni Tail
open R (rat)

namespace Decoder

def decode {B : Type} (parse : Parser B) : Assemble.Decoder := decoder parse

end Decoder

namespace Final
variable {B : Type} (parse : Parser B) (U : Ultra Trials)

def Accepts {u : Family} (q : Proposal u) :=
  ∃ ys s, parse u q ys = some s ∧ ∃ x, s.Accepts x

variable {U} (fine : Fine U)

/- Family-level soundness suffices for the positive stream. This does
not assert that the proposed answer sheet itself is realizable. -/
variable {G : Type} [Lean.Grind.IntModule G] [LT G]
def Closes (G : Type) [Lean.Grind.IntModule G] [LT G] (U : Ultra Trials) :=
  ∀ u, ∀ q ∈ proposals u, Accepts parse q →
    let m := (compile q.1).machine
    ∀ k, ∃ n ≥ k, Frame.Pass62.Ends (G:=G) U m.schedule (m.Test q.1) n

end Final
end EH26
