module

public import EH26.Chart50
public import EH26.Option50Pivots

/-! Read the common q at any cell point. It consists of the basis
functions and a fixed list of coefficient polynomials. A shifted point
recovers exactly the corresponding transported slots. -/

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

open Move49 Natural
variable (D : Ready P) (f : Map P.N.F K) (ps : Polys P)

def readPoly (y : List K) (a : Env (Coeff50.Entry P.layout) × Term) :=
  a.2.eval (ops K) (Coeff50.entries D.blocks.plan.ref a.1 (transport f P.N.r [])
    (Chart50.read D f y))

def readQ (y : List K) :=
  D.V.es.map (fun e => val (e.evalOver f y)) ++ ps.map (fun a => val (readPoly D f y a))

theorem gamma {y : List K} (eq : readQ D f ps y = qValues D ps f) : D.V.agrees f y := by
  have a := congrArg (List.take D.V.es.length) eq
  simp only [qValues,slots,List.map_append,List.map_map,readQ] at a
  have t (u : Move49.Expr P.N.F → Group K) (xs : List (Group K)) :
      (D.V.es.map u ++ xs).take D.V.es.length = D.V.es.map u := by
    simpa only [List.length_map] using (@List.take_left _ (D.V.es.map u) xs)
  simp only [t] at a
  intro e m
  exact ((List.map_inj_left.mp a) e m).symm

namespace Shift
variable {D f} {φ : Map P.N.F K} {i : Index} {b : B}
variable (ivK : EH26.Sweep.Scalar.Field.Uni.P.IVT K)

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem reflexive (D : Ready P) (f : Map P.N.F K) (i : Index) :
    Shift D i (P.N.r.color i) f f :=
  ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K] in
theorem basis_context (h : Shift D i b f φ) :
    φ.env (ctx P.N.r D.V.s) = f.env (ctx P.N.r D.V.s) := by
  have left {x} (t : D.V.start x) : x ≤ (D.blocks.plan.slot i).a :=
    Std.le_of_lt (Lean.Grind.Preorder.lt_trans (D.V.early x t) (past D i).lt)
  apply context_eq h.base
  · intro x m
    apply h.X
    rcases D.V.avoid _ m with a|a
    · exact .inl (left a)
    exact .inr (Std.le_of_lt (Lean.Grind.Preorder.lt_trans ((D.blocks.plan.localSlot i).trans D.blocks.plan.aIn).2 a))
  exact fun x m => h.Z _ (left (D.V.guard _ m))

include ivK

theorem basis_value (h : Shift D i b f φ) {e : Expr P.N.F} (m : e ∈ D.V.es) :
    e.evalOver f (point P φ) = φ.map (e.apply P.N.vs) := by
  have fixed : ∀ x ∈ e.coeffs, φ.map x = f.map x := fun x hx =>
    basis_coeff D ivK h.basis_context (List.mem_flatMap.mpr ⟨e,m,hx⟩)
  clear m
  induction e with
  | coeff x => exact (fixed _ (.head _)).symm
  | coord n =>
    rw [Expr.apply,Expr.evalOver,point,List.getElem?_map]
    cases P.N.vs[n]? with
    | none => exact (Review49.map_zero φ).symm
    | some => rfl
  | add _ _ u v =>
    rw [Expr.evalOver,Expr.apply,show ∀ x y, φ.map (x+y) = φ.map x + φ.map y from φ.add,
      u (fun _ p => fixed _ (List.mem_append_left _ p)),v (fun _ p => fixed _ (List.mem_append_right _ p))]
  | mul _ _ u v =>
    rw [Expr.evalOver,Expr.apply,show ∀ x y, φ.map (x*y) = φ.map x * φ.map y from φ.mul,
      u (fun _ p => fixed _ (List.mem_append_left _ p)),v (fun _ p => fixed _ (List.mem_append_right _ p))]

theorem poly_value (h : Shift D i b f φ) (a : Env (Coeff50.Entry P.layout) × Term) :
    readPoly D f (point P φ) a = φ.map (poly D a) := by
  unfold poly readPoly
  rw [← φ.term]
  apply congrArg (a.2.eval _)
  funext d u k
  let e := a.1 d u k
  obtain ⟨n,v⟩ := List.getElem?_of_mem (l.allB e.b)
  change Chart50.inverse D f e.b (point P φ) e.i e.j = φ.map (e.get D.blocks.plan.ref P.N.r D.a)
  rw [(Chart50.option D f ivK h e.b).2,← Coeff50.named _ l.new e _ _ n v,← φ.term,map_env]
  have eq : (List.ofFn D.a).map φ.map = List.ofFn (table D φ) := by
    apply List.ext_getElem <;> simp [table]
  rw [eq]
  exact (Coeff50.named D.blocks.plan.ref l.new e (transport φ P.N.r []) (table D φ) n v).symm

theorem readQ_eq (ps : Polys P) (h : Shift D i b f φ) : readQ D f ps (point P φ) = qValues D ps φ := by
  simp only [readQ,qValues,slots,List.map_append,List.map_map,Function.comp_def]
  congr 1
  · exact List.map_congr_left fun _ m => congrArg val (h.basis_value ivK m)
  exact List.map_congr_left fun a _ => congrArg val (h.poly_value ivK a)

end Shift

theorem start (ivK : EH26.Sweep.Scalar.Field.Uni.P.IVT K) :
    readQ D f ps (point P f) = qValues D ps f :=
  (Shift.reflexive D f J.a).readQ_eq ivK ps

end EH26.Frame.Option50
