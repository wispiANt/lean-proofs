module

public import EH26.AtlasVisit56
public import EH26.Round55

/-! Exact pullback of the selected slate at the end of an answered sweep.
The selection may be empty, or a subword of the complete play. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace EH26.Frame.Terminal57
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Seed48 Move55
open Forward56 Lead52 Dominance53 Coeff55
open scoped Classical
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} {w : Witnesses D} {ps : Polys P}
  {a : Entries (Group (w.U.Power P.N.F))} {m : Nat}
  {K G : Type} [Lean.Grind.Field K] [LT K] [LE K]
  [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]
  [Lean.Grind.IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [Lean.Grind.OrderedAdd G] (ν : Valuation K G)
  (paint : Index → B) (g : Entries G) (tp : Nat → Tape K)
  (rank : Index → Nat) (z : Index → Fin l.width → K)

def played (x : Index) : Tape K :=
  push (extendZ (z x)) (tail (tp (rank x)))

theorem typed_played (x : Index) (ht : Typed s (tail (tp (rank x)))) :
    Typed (.play s l) (played tp rank z x) :=
  ⟨ht,fun j hj => by simp [played,push,extendZ,Nat.not_lt.mpr hj]⟩

theorem read_block {I : Type} (f : I → List G) (n : Nat) (xs : List I)
    (size : ∀ i ∈ xs, (f i).length = n)
    {r : Nat} {x : I} (atX : xs[r]? = some x)
    {k : Nat} {u : G} (atU : (f x)[k]? = some u) :
    (xs.flatMap f)[r*n+k]? = some u := by
  induction xs generalizing r with
  | nil => simp at atX
  | cons i xs ih =>
    rw [List.flatMap_cons]
    cases r with
    | zero =>
      simp at atX
      subst i
      simpa using (List.getElem?_append_left (l₂:=xs.flatMap f)
        (List.getElem?_eq_some_iff.mp atU).choose).trans atU
    | succ r =>
      rw [Nat.succ_mul,List.getElem?_append_right (by rw [size i (.head _)]; omega),
        size i (.head _),show r*n+n+k-n = r*n+k by omega]
      exact ih (fun j hj => size j (.tail _ hj)) atX

variable (tab : Table w ps a m) (T : Tests) (names : ∀ cs, (tab cs).map Line.term = termsAt T cs.length) (e : Env K) (base : Fin P.m → K) (b : Fin (Profile50.coeffs D).length → K) (pre : List G) (old : pre.length = a.common.length) (d : Divisible G)

def retained (g : Entries G) (n m : Nat) : Entries G :=
  ⟨g.common.take n,fun x => (g.site x).take m⟩

end EH26.Frame.Terminal57
