module

public import EH26.Half86.GraphSound

/-! Generated data checked by Lean independently of the generator. -/

@[expose] public section
namespace EH838Upper120
open Half.Graph
noncomputable section

/-- A run of n identical values preceding a list. -/
def copies (v : Nat) (l : List Nat) : Nat → List Nat
  | 0 => l
  | n+1 => v :: copies v l n

/-- Successive length/value pairs describe a 120-entry stage row. -/
def expand : List Nat → List Nat
  | n :: v :: s => copies v (expand s) n
  | _ => []

end
end EH838Upper120
