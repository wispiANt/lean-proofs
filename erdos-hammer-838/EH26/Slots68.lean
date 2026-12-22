module

public import EH26.Truth67Menu

/-! Align the full symbol order of a physical menu with the one-based
ranks used by Symbols61. Common keys project to the pivot. -/

@[expose] public section
namespace EH26.Frame.Slots68
open Std Describe60
open scoped Classical
variable {a n : Nat}

def keys (a n : Nat) : Symbols61.Keys (Truth67.Key a) (Fin a ⊕ Fin a) where
  list := Truth67.keys a n
  nodup := by
    apply List.Pairwise.imp _ (Truth67.ordered a (id : Fin n → Fin n) (fun _ _ h => h))
    intro u v lt e; subst v; exact Nat.lt_irrefl _ lt
  name p s j := if j.1 = 0 then (s,.inl j.2,p) else (s,.inr j.2,j.1-1)
  keep p _ j := match j.2.1 with | .inl _ => j.2.2 == p | .inr _ => true

end EH26.Frame.Slots68
