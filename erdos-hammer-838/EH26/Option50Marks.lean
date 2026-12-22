module

public import EH26.Option50Observe

/-! Arbitrary polynomial observations on every subtuple are preserved
together, including the omitted-value convention for zeros. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Option50
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Lean.Grind.Preorder
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {T : EndTest B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}

variable {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K]

variable {V : Type} [Lean.Grind.Field V] [LT V] [LE V] [LawfulOrderLT V]
  [IsLinearOrder V] [Lean.Grind.OrderedRing V]

open Cert50 EH25.SweepOnline Natural

def marks (T : Tests) (back : Bool) (w : Index → Tape K) (xs : List Index) :=
  (parts (orient back xs)).flatMap (actual T w)

theorem marks_map (T : Tests) (back : Bool) (g : Map K V)
    (w : Index → Tape K) (xs : List Index) :
    marks T back (copyTape g ∘ w) xs = remap (Cert50.embedded g).apply (marks T back w xs) := by
  have e : actual T (copyTape g ∘ w) = fun zs => remap (Cert50.embedded g).apply (actual T w zs) :=
    funext (actual_map g T w)
  simp only [marks,e,remap,List.map_flatMap]

theorem marks_eq (T : Tests) (back : Bool) (w z : Index → Tape K) (xs ys : List Index)
    (e : xs.map w = ys.map z) : marks T back w xs = marks T back z ys := by
  let f (ws : List (Tape K)) : Marks (Group K) :=
    (T.filter (fun p => p.1 == ws.length)).map fun p =>
      let x := p.2.eval (ops K) (read ws)
      (sign x,Valued.value (Natural.value K) x)
  have a (v : Index → Tape K) (us : List Index) :
      marks T back v us = (parts (orient back (us.map v))).flatMap f := by
    rw [← orient_map,parts_map,List.flatMap_map]
    simp only [marks,f,List.length_map]
    rfl
  rw [a,a,e]

theorem Comparison.marks {D : Ready P} {L R xs ys : List Index} {i : Index} {b : B}
    {f φ : Map P.N.F K} {g h : Map K V} (m : Comparison D L R xs ys i b f φ g h)
    (cs : List Profile50.Code) (valid : ∀ a ∈ cs, Profile50.Supported D L R a)
    (T : Tests) (back : Bool) :
    let obs := Option50.marks T back (copyTape f ∘ Profile50.word D cs)
    (obs xs).map Prod.fst = (obs ys).map Prod.fst ∧
      (nonzero (obs xs)).map (Cert50.embedded g).apply =
        (nonzero (obs ys)).map (Cert50.embedded h).apply := by
  intro obs
  have e := marks_eq T back _ _ _ _ (m.tapes cs valid)
  rw [marks_map _ _ g,marks_map _ _ h] at e
  refine ⟨?_,?_⟩
  · simpa only [remap,List.map_map,Function.comp_def] using! congrArg (List.map Prod.fst) e
  rw [← remap_values,← remap_values]; exact congrArg nonzero e

end EH26.Frame.Option50
