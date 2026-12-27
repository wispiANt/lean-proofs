module

public import ShanLinear.Assignment
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Perm

@[expose] public section
namespace ShanLinear
open Finset
abbrev F := ZMod 307
instance prime307 : Fact (Nat.Prime 307) := ⟨by norm_num⟩

def D : Finset F := {0,1,3,23,29,41,88,103,133,160,181,185,224,231,241,275,294,299}

theorem dsize : D.card = 18 := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem diff_all (z : F) : ∃ a ∈ D, ∃ b ∈ D, a - b = z := by
  have h : ∀ i : Fin 307, ∃ a ∈ D, ∃ b ∈ D, a - b = (i.val : F) := by decide +kernel
  simpa using h ⟨z.val, z.val_lt⟩

end ShanLinear
