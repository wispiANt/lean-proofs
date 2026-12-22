module

public import EH26.Chain65End
public import EH26.Table66Check

/-! Compile from the last alphabet. A section of each prior map transports
decidable equality to the preceding alphabet. -/

@[expose] public section
namespace EH26.Frame.Table66
open Trajectory Cert50 Cert64

variable {A B : Type} (l : Round A B) [i : DecidableEq B]

def priorEq : DecidableEq A := fun x y =>
  decidable_of_iff (l.extend x = l.extend y)
    ⟨fun h => by simpa only [l.legal] using congrArg l.prior h,congrArg _⟩

def plan (d : Cert64.Fixed) : Det53.Plan B :=
  ⟨d.shared,d.common,l.new.map fun b =>
    (b,l.width,d.sites[l.new.idxOf b]?.getD (.pure (.truth false)))⟩

def fixedRecipe (d : Cert64.Fixed) (p : Step) : Recipe B :=
  ⟨p.oldCommon,p.oldLocal,fun cs => readAt d.rows (cs.map l.new.idxOf) []⟩

theorem plan_eq (d : Cert64.Fixed) : plan l d = d.plan l := by
  have h := Subsingleton.elim i (Classical.typeDecidableEq B)
  cases h
  rfl

theorem fixed_eq (d : Cert64.Fixed) (p : Step) : fixedRecipe l d p = d.recipe l p := by
  have h := Subsingleton.elim i (Classical.typeDecidableEq B)
  cases h
  rfl

end EH26.Frame.Table66
