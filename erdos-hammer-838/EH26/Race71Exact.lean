module

public import EH26.Race71

/-! The scalar condition is also necessary. Embed every m-role test into a
word of length m+1, so this includes arity zero even when the game tests
only positive lengths. Reversing a traversal simply reindexes this word. -/

@[expose] public section
namespace EH26.Frame.Race71
open Std Cert50 Describe60 Pass62 Truth67
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
variable {A B : Type} [DecidableEq B] {k d a : Nat}
  (o : Sweep.Pivot.OrderTable (Order69.Label a)) (valid : Truth70.Valid o)
  (l : Block k d) (x : Matrix R k d) (h : Independent x l)
  (u : Menu B a) (C : Syntax60.Cert A B)

open Race69 (atColor Supported generated)

def Tested : Prop :=
  ∀ n : Nat, 0 < n → ∀ f : Nat → B,
    Race68.holds x (allTests (n:=n) o l u
      (fun i => f (pos C.l.back n i.val)) C.races)

include valid h in
theorem complete (ok : Tested o l x u C) :
    (scalar o l u C).holds (ops R) (envM x) := by
  apply (scalar_iff o l x u C).mpr
  intro m _ bs _
  let f := fun i => bs[pos C.l.back (m+1) i]?.getD C.l.dummy
  let cs := fun i : Fin (m+1) => f (pos C.l.back (m+1) i.val)
  have eq : atColor C m bs = cs ∘ Fin.castSucc := by
    funext i
    simp only [atColor,Function.comp_apply,cs,f,inv _ i.castSucc.isLt]
    rfl
  rw [eq,restrict o valid l x h u cs Fin.castSucc (fun _ _ lt => lt) C]
  have sub : (List.finRange m).map Fin.castSucc ∈ parts (List.finRange (m+1)) := by
    rw [parts_mem,List.finRange_succ_last]
    exact List.sublist_append_left ..
  intro ts mem
  exact ok (m+1) (Nat.succ_pos _) f ts (List.mem_flatMap.mpr ⟨_,sub,mem⟩)

include valid h in
theorem exact_iff (supp : Supported C) :
    (scalar o l u C).holds (ops R) (envM x) ↔ Tested o l x u C :=
  ⟨fun ok _ _ _ => all o valid l x h u _ C supp ok,complete o valid l x h u C⟩

end EH26.Frame.Race71
