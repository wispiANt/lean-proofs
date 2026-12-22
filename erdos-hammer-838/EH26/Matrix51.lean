module

public import EH26.Matrix51Chart
public import EH26.Matrix51Tests

/-! The local option and protection predicates in the
semantic scheme are mixed formulas over the current parameters. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Matrix51
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Natural Option50
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {T : EndTest B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
variable {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K]
open Local51
variable {X : Type} {i : Index} {C : Params K} {E : X → Env K}
  {D : Ready P} {f : Map P.N.F K} {y y' : X → List K} {z : X → Nat → K}

namespace Data
variable (a : Data D f i C)
include a

theorem readQ (ps : Polys P) (hy : Tuple C E y P.N.vs.length) (q : List (Group K)) :
    Def C E (fun x => Option50.readQ D f ps (y x) = q) := by
  let fs : List (X → K) :=
    D.V.es.map (fun e x => e.evalOver f (y x)) ++ ps.map (fun p x => readPoly D f (y x) p)
  have ok : ∀ u ∈ fs, Fn C E u := by
    intro u m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨e,t,rfl⟩ := List.mem_map.mp m
      exact a.basis hy t
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
    exact a.poly hy p
  simpa only [fs,List.map_append,List.map_map,Function.comp_def,Option50.readQ] using
    value_list fs ok q

theorem recover (b : B) (hy : Tuple C E y P.N.vs.length)
    (hz : ∀ k, Fn C E (fun x => z x k)) :
    Def C E (fun x =>
      let w := Chart50.raw D f i (z x)
      applyMat (Chart50.inverse D f b (y x)) (applyMat (Chart50.forward D f b (y x)) w) = w) :=
  eq_vector (u := fun x => applyMat (Chart50.inverse D f b (y x))
    (applyMat (Chart50.forward D f b (y x)) (Chart50.raw D f i (z x))))
    (w := fun x => Chart50.raw D f i (z x))
    (apply_mat _ _ (a.inverse b hy) (a.coords b hy hz)) (a.raw hz)

theorem option (ivK : EH26.Sweep.Scalar.Field.Uni.P.IVT K) (S : Span50.Samples D)
    (b : B) (ps : Polys P) (hy : Tuple C E y P.N.vs.length)
    (hz : ∀ k, Fn C E (fun x => z x k))
    (q : List (Group K)) (u : Col (Group K) (P.layout.dim b)) :
    Def C E (fun x =>
      let w := Chart50.raw D f i (z x)
      let c := applyMat (Chart50.forward D f b (y x)) w
      Cert50.region D f (some i) (y x) ∧ Option50.readQ D f ps (y x) = q ∧
      Chart50.span D f S b w ∧ (∀ j, 0 < c j) ∧ values (Natural.value K) c = u) := by
  let c (x : X) := applyMat (Chart50.forward D f b (y x)) (Chart50.raw D f i (z x))
  have t := a.coords b hy hz
  have good := (positive (u:=c) t).both (values_eq (u:=c) t u)
  exact ((a.region hy).both ((a.readQ ps hy q).both ((a.recover b hy hz).both good))).congr
    (fun x => reconstruct_iff D f ivK S b ps i (y x) (z x) q u)

theorem protects (b : B) (hy : Tuple C E y P.N.vs.length) (hy' : Tuple C E y' P.N.vs.length)
    (u : Col (Group K) (P.layout.dim b)) :
    Def C E (fun x => Protects (Natural.value K) (EH26.Frame.compose
      (Chart50.forward D f b (y' x)) (Chart50.inverse D f b (y x))) u) :=
  test_correction (M:=fun x => EH26.Frame.compose (Chart50.forward D f b (y' x))
    (Chart50.inverse D f b (y x))) (a.change b hy hy') u

end Data

end EH26.Frame.Matrix51
