module

public import EH26.Start61Decode

@[expose] public section
set_option maxHeartbeats 1000000
set_option Elab.async false
noncomputable section
set_option linter.unusedSectionVars false
namespace EH26.Frame.Start61
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Rank54
open Seed48 hiding sign
open Valued.Indexed hiding Index Source
open Matrix54 Matrix54Span Initial54 Support56 AtlasVisit56
open scoped Classical
open Syntax60 Erdos838.Sweep
variable {A B : Type} (C : Cert A B) {I : Type} (U : Ultra I)

variable {width : Nat} {extra : Word53.Source B} {resp : Rank54.Program B}
  (shape : Shape C width extra resp)
  (M : Type) [Lean.Grind.IntModule M] [LT M] [LE M] [LawfulOrderLT M] [IsLinearOrder M]
  [Lean.Grind.OrderedAdd M] (p : Input C U M)
  {cap : I → Nat} (tall : Tall U cap) (div : Divisible M)
  (fam : Family C U M p) (base : Fin C.m → Scalar U)
local notation "firstEnv" => read [p.tape (p.loc 0)]
local notation "obs" => seen C U M p
local notation "gm" => game C U base M p
local notation "tmp" => game C U (fun _ => 0) M p

include tall div shape fam
theorem common (f : Nat → B) (sig : (tmp).signs f)
    (same : cone (tmp).older = cone ((tmp).lower f)) :
    ∃ z, ∀ i : Fin p.xs.length, Common C U (read [p.tape (p.xs.get i)]) z := by
  obtain ⟨g,eq⟩ := Value55.lift_report U tall div C.tests (f ∘ p.rank) p.tape p.xs
    (p.entries f) (p.marks f) sig same
  have len : g.common.length = (p.entries f).common.length :=
    (List.cons.inj (congrArg Report.sizes eq)).1
  exact (decode C U shape (Valued.second U tall) (f ∘ p.rank) p.tape p.xs ⟨0,p.pos⟩
    g (len.trans (fam.lengths f)) (by rw [eq]; exact (fam.checked f).1)).1.2.2

theorem initial (hbase : Common C U firstEnv base)
    (f : Nat → B) (allowed : Allowed C U M p f)
    (sig : (obs).map Prod.fst = (p.marks f).map Prod.fst)
    (same : cone (Cert50.nonzero (obs)) = cone (Cert50.nonzero (p.marks f))) :
    ∃ f, (∀ i, i < (gm).n → (gm).allowed i (f i)) ∧ (gm).signs f ∧
      (gm).older.length = ((gm).lower f).length ∧ cone (gm).older = cone ((gm).lower f) ∧
      ∀ q : List (Gamma U), q.length = ((gm).common f).length →
        cone (q ++ (gm).older) = cone ((gm).common f ++ (gm).lower f) →
        ∃ y, (gm).cell 0 y ∧ (gm).q y = q := by
  refine ⟨f,allowed,sig,?_,same,?_⟩
  · change (Cert50.nonzero (obs)).length = (Cert50.nonzero (p.marks f)).length
    rw [← Word53.count_ok,← Word53.count_ok,sig]
  intro q len eq
  let b := p.entries f
  let S := List.range' C.recipe.oldCommon (b.common.length - C.recipe.oldCommon)
  have lt : ∀ k ∈ S, k < (b.common ++ p.xs.flatMap b.site).length := by
    intro k hk
    simp [S,List.mem_range'] at hk
    rw [List.length_append]
    omega
  have lq : q.length = b.common.length - C.recipe.oldCommon := by
    change q.length = (b.common.drop C.recipe.oldCommon).length at len
    rwa [List.length_drop] at len
  obtain ⟨g,hg,lg,hpin⟩ := Value55.lift_report_fixed U tall div C.tests (f ∘ p.rank)
    p.tape p.xs b (p.marks f) p.nd sig S lt q (by simp [S,lq])
    (by unfold S; rw [Game57.suffix]; exact eq)
  obtain ⟨hi,hi'⟩ := p.get 0 p.pos
  let i : Fin p.xs.length := ⟨p.rankPos 0,hi⟩
  obtain ⟨regular,start,_⟩ :=
    decode C U shape (Valued.second U tall) (f ∘ p.rank) p.tape p.xs i g
      (lg.trans (fam.lengths f)) (by rw [hg]; exact (fam.checked f).1)
  have pinOk := Game57.pin g.common (p.xs.flatMap g.site) q C.recipe.oldCommon
    (by rw [lg]; exact lq) (by rw [lg] at * <;> exact hpin)
  obtain ⟨ys,ly,t,β,st⟩ := start
  have ini := st i
  have reg := regular.1.2.1 i
  have valid := regular.2.1 i
  change p.xs.get i = p.loc 0 at hi'
  rw [hi'] at ini reg valid
  obtain ⟨cell0,named,basis,record⟩ := ini
  have fr := frame_of_cell C U reg valid hbase true ly cell0 named
  exact ⟨((ys,t),β),⟨fr,cell0,basis⟩,record.trans pinOk⟩

end EH26.Frame.Start61
