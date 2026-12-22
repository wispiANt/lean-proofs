module

public import EH26.Fill62
public import EH26.Response62

@[expose] public section
set_option maxHeartbeats 1000000
noncomputable section
set_option linter.unusedSectionVars false
namespace EH26.Frame.Support62
open Syntax60

open Erdos838.Sweep
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Seed48 Rank54
open Valued.Indexed hiding Index Source
open Matrix54 Matrix54Span Initial54 Support56 AtlasVisit56
open scoped Classical
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Witnesses D) (ps : Polys P)
  {a : Entries (Group (w.U.Power P.N.F))} {m : Nat} (tab : Coeff55.Table w ps a m)
  {I : Type} (U : Ultra I)
variable (T : Tests) (slots : Slots B) (rules : Rules B)

local notation "C" => Syntax60.project w ps tab T slots rules
variable {K : Type} [Lean.Grind.Field K] [LT K]

theorem projected (x y : Tape K) (h : Support56.Agree w (read [x]) (read [y])) :
    (Response62.pair (C)).holds (ops K) (read [x,y]) := by
  simp only [Response62.pair,Sentence.holds,same_iff,every_ok,Sentence.all_iff,
    (C).l.allB,true_implies,Subst.eval (projections x y).1,Subst.eval (projections x y).2]
  refine ⟨?_,?_,?_,?_⟩
  · rintro i (_|⟨z,ys⟩) len
    · simp at len
    exact h.matrix i ys (by simpa using! len) z
  · rintro i (_|⟨z,ys⟩) len
    · contradiction
    have : ys = [] := by simpa using len
    subst ys
    exact h.basis ⟨_,List.get_mem _ i⟩ z
  · intro b j
    change (Support56.refTerm w b j).eval _ _ = (Support56.refTerm w b j).eval _ _
    erw [Support56.ref_ok,Support56.ref_ok,h.refEq]
  · rw [Cell48.all_iff]
    intro ys len
    rw [test,Matrix54Span.allTuple]
    intro t
    rw [test,Matrix54Span.allTuple]
    intro β
    rw [test,Sentence.all_iff]
    intro u hu
    have h₀ := raised (raised (raised (projections x y).1 ys) (List.ofFn t)) (List.ofFn β)
    have h₁ := raised (raised (raised (projections x y).2 ys) (List.ofFn t)) (List.ofFn β)
    simp only [List.length_ofFn,len] at h₀ h₁
    unfold Response62.shift
    rw [Sentence.holds,Subst.eval h₀,Subst.eval h₁]
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp hu
    simpa only [List.length_ofFn,len] using!
      expr_eq (Profile50.coeffs D) (read [x]) (read [y]) ys (List.ofFn t) (List.ofFn β)
        List.length_ofFn e (fun _ j => List.mem_flatMap.mpr ⟨e,m,j⟩)

variable [LE K] {G : Type} [Lean.Grind.IntModule G] [LE G] [LT G]

theorem projected_source (ν : Valuation K G) (paint : Index → B) (r : Index → Tape K)
    (g : Entries G) (xs : List Index)
    (h : Value55.holds ν (Support56.source w) paint r g xs) :
    Value55.holds ν (Response62.source (C)) paint r g xs := by
  have k := (Support56.source_iff_value w ν paint r g xs).mp h
  simp only [Value55.holds,Response62.source,Valued.Indexed.Source.holds,Valued.Indexed.world,
    Valued.Indexed.stack,Value55.data,Valued.eval,Valued.Formula.holds,
    List.map_cons,List.map_nil,not_exists,Classical.not_not]
  exact fun i ρ => projected w ps tab T slots rules _ _ (k i (ρ 0))

end EH26.Frame.Support62
