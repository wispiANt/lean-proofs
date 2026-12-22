module

public import EH26.Same81

/-! A packet from the passes of a
schedule on one line. The static checks and the stored sources hold by
construction, so the free columns exist and every observation is true. -/

@[expose] public section
set_option maxHeartbeats 2000000
noncomputable section
namespace EH26.Frame.Plan81
open Std Trajectory Cert50 Natural Linear Free80 Cert64 Truth67 Run70 Wire72 Test69
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open R.Enum (Block)
open Records74 (StaticAll fillAll KeptAll Ready)
open Records75 (Embeds)

section signs
variable {G C J : Type} [Lean.Grind.IntModule G] [LE G] [LT G] [LawfulOrderLT G]
  [IsLinearOrder G] [Lean.Grind.OrderedAdd G] [DecidableEq C] {a : Nat}
  {o : EH26.Sweep.Pivot.OrderTable (Order69.Label a)} {k d : Nat} {l : Block k d}
  {x : Matrix R k d} {h : R.Enum.Independent x l} {c : Index → C} {S : J → Side G} {m : J → Menu C a}

/-- The common selection of `Signs` matches the array of each pass. -/
theorem signs_match (signs : Signs o l x h c S m) (j : J) (n : Nat)
    (fits : Free80.Fits (m j) (S j).common.length n) :
    Joint76.Matches c (S j).common (S j).site
      (Joint76.formal o l x h (S j).common.length n (glob (m j)) (loc (m j))) := by
  intro N bs tests
  have shape : Joint76.formal o l x h (S j).common.length n (glob (m j)) (loc (m j)) N bs =
      Array74.formal o l x h (m j) N bs (List.finRange N) := by
    unfold Joint76.formal Array74.formal glob loc
    rw [Joint76.listed _ _ _ fits.common]
    congr 1
    apply congrArg (fun g => (List.finRange N).flatMap g)
    funext i
    exact Joint76.listed _ _ _ (fits.sites (bs i)) _
  obtain ⟨g,inc,col,ok⟩ := signs N bs (tests.map fun p => (j,List.finRange N,p))
  refine ⟨(List.finRange N).map g,Array74.line inc,?_,fun p hp => ?_⟩
  · rw [List.map_map]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_finRange,List.getElem_ofFn,Function.comp_apply]
      exact congrFun col _
  · have s := ok _ (List.mem_map_of_mem hp)
    rw [shape,List.flatMap_map]
    exact Joint76.negative s.symm
end signs

variable {C : Type} [DecidableEq C] {L : Line C}

/-- A number of labels which is enough for all passes. -/
def Chain.labels (cs : List C) {Y : Type} [DecidableEq Y] {s : Schedule Y} {e : Embeds C Y}
    {T : Tests} (ch : Chain L s e T) : Nat :=
  ((slotList s).flatMap fun j => (ch.supply j).new.common).length +
    2*(cs.length*((slotList s).map fun j => (ch.supply j).width+(ch.supply j).width).sum)

end EH26.Frame.Plan81
