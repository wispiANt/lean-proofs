module

public import EH26.Fill62Table

@[expose] public section
set_option maxHeartbeats 1000000
set_option Elab.async false
noncomputable section
set_option linter.unusedSectionVars false
namespace EH26.Frame.Fill62
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Rank54
open Seed48 hiding sign
open Valued.Indexed hiding Index Source
open Matrix54 Matrix54Span Initial54 Support56 AtlasVisit56
open scoped Classical
open Syntax60 Erdos838.Sweep
variable {A B : Type} (C : Cert A B) {I : Type} (U : Ultra I)
local notation "K" => Scalar U
local notation "V" => valuation U

open Terminal57
variable (M : Type) [Lean.Grind.IntModule M] [LT M] (p : Input C U M)
  (base : Fin C.m → Scalar U)
local notation "tp" => tapes C U M p
local notation "bd" => board C U base tp
local notation "G" => Gamma U

theorem bound (b : B) : C.layout.dim b ≤ (C.l.new.map C.layout.dim).sum := by
  suffices ∀ l : List B, b ∈ l → C.layout.dim b ≤ (l.map C.layout.dim).sum from this _ (C.l.allB b)
  intro l m
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp m with rfl | k
    · omega
    exact Nat.le_trans (ih k) (Nat.le_add_left _ _)

theorem pinned (g : Entries G) (y : State C U) (pre : List G)
    (packed : g.common = pre ++ Syntax60.proposed C U tp y) (old : pre.length = C.recipe.oldCommon)
    (x : Index) (b : B) (z : Fin C.l.width → K)
    (len : (g.site x).length = block C)
    (pin : (bd).u V (p.rank x) b z y =
      listAt (Valued.coordinate (g.common ++ g.site x)) C.offset (C.layout.dim b))
    (j : Fin (C.layout.dim b)) :
    (g.site x)[C.recipe.oldLocal + j.val]? = some ((V).val ((bd).coords b y (p.rank x) z j)) := by
  have le := bound C b
  have lt : C.recipe.oldLocal+j.val < (g.site x).length := by rw [len,block]; omega
  have common : g.common.length = C.recipe.oldCommon + C.size := by
    simp [packed,Syntax60.proposed,Forward56.valuesOf,old,Cert.size]
  have eq := congrArg (fun xs : List G => xs[j.val]?.getD 0) pin
  change ((List.finRange (C.layout.dim b)).map
    (values V ((bd).coords b y (p.rank x) z)))[j.val]?.getD 0 = _ at eq
  simp [AtlasVisit56.listAt,List.finRange,values,j.isLt,Cert.offset,← common,
    Nat.add_assoc,Valued.coordinate,List.getElem?_append_right,lt] at eq
  rw [List.getElem?_eq_getElem lt]
  refine congrArg some (eq.symm.trans ?_)
  erw [List.getElem?_map,List.getElem?_ofFn]; simp [values]; rfl

/-- Discharge the terminal tuple obligation using only the certificate,
the names of its tests and the algebraic coefficient table. -/
theorem fill (fam : Family C U M p) (table : Table C) : Finish61.Fill C U M p base := by
  intro f g pre y z cell packed old xs _ pass typed len fits pin
  let paint := f ∘ p.rank
  let cs := xs.map paint
  have size : cs.length = xs.length := List.length_map _
  let ix (i : Fin cs.length) := xs.get (i.cast size)
  have hit (i : Fin cs.length) : xs[i.val]? = some (ix i) := by
    simp [ix,show i.val < xs.length from (i.cast size).isLt]
  have mem (i : Fin cs.length) := List.mem_of_getElem? (hit i)
  have color (i : Fin cs.length) : cs.get i = paint (ix i) := by simp [cs,ix]
  let u (i : Fin cs.length) := (bd).coords (cs.get i) y (p.rank (ix i)) (z (ix i))
  let out (i : Fin cs.length) := played tp p.rank z (ix i)
  have valid (i : Fin cs.length) : (bd).valid (p.rank (ix i)) (cs.get i) (z (ix i)) y := by
    rw [color]; exact fits _ (mem i)
  have vals (i : Fin cs.length) (j : Fin (C.layout.dim (cs.get i))) :
      (g.site (ix i))[C.recipe.oldLocal+j.val]? = some ((V).val (u i j)) := by
    unfold u
    revert j
    rw [color]
    exact pinned C U M p base g y pre packed old _ _ _ (len _ (mem i)) (pin _ (mem i))
  have out_eq : List.ofFn out = xs.map (played tp p.rank z) := by
    apply List.ext_getElem <;> simp [out,ix,size]
  have ans := decode C U cs tp base y table cell.1 pre old
    (Value55.selected V C.tests paint p.tape g xs) packed
    (by simp [Value55.selected,Slate.report,List.map_map,Function.comp_def,cs]) pass
    u (fun i => (valid i).2)
    (fun i j => by
      simp only [Value55.selected,List.flatMap_map]
      exact read_block g.site (block C) xs len (hit i) (vals i j))
    out (fun i => typed_played tp p.rank z _ (typed _ (mem i)))
    (fun i => (Syntax60.matrices C U base tp).recover _ _ cell.1 _ (valid i).1)
  rw [out_eq,fam.names] at ans
  simpa only [Lead52.termsAt,size,List.map_map,Function.comp_def,Value55.actual,Value55.selected]
    using! ans

end EH26.Frame.Fill62
