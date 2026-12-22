module

public import EH26.Def51
public import EH26.Matrix51Span

/-! The field parameters sufficient for one transition. Completed
answers appear only at references and at the current cell supports.
No entries at earlier active visits are required. -/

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

structure Data (D : Ready P) (f : Map P.N.F K) (i : Index) (C : Params K) : Prop where
  base : ∀ j k, C.ok (f.map (P.N.r.base j k))
  X : ∀ x k, C.ok (f.map (P.N.r.X x k))
  refZ : ∀ b k, C.ok (f.map (P.N.r.Z (D.blocks.plan.ref b) k))
  coeff : ∀ x ∈ D.V.es.flatMap Move49.Expr.coeffs, C.ok (f.map x)
  block : ∀ d j k, C.ok (f.env (ctx P.N.r (D.blocks.support (some i))) d j k)

theorem val_match {n : Nat} (w : Col K n) (u : Col (Group K) n) :
    (∀ j, val (w j) = u j) ↔ values (Natural.value K) w = u :=
  ⟨fun h => funext h,fun e => congrFun e⟩

theorem reconstruct_iff (D : Ready P) (f : Map P.N.F K)
    (ivK : EH26.Sweep.Scalar.Field.Uni.P.IVT K) (S : Span50.Samples D)
    (b : B) (ps : Polys P) (i : Index) (y : List K) (z : Nat → K)
    (q : List (Group K)) (u : Col (Group K) (P.layout.dim b)) :
    let w := Chart50.raw D f i z
    let c := applyMat (Chart50.forward D f b y) w
    (Cert50.region D f (some i) y ∧ readQ D f ps y = q ∧
      applyMat (Chart50.inverse D f b y) c = w ∧ (∀ j, 0 < c j) ∧
      values (Natural.value K) c = u) ↔
    (Cert50.region D f (some i) y ∧ readQ D f ps y = q ∧
      Chart50.span D f S b w ∧ (∀ j, 0 < c j) ∧ values (Natural.value K) c = u) := by
  intro w c
  constructor
  · rintro ⟨m,e,r,t⟩
    exact ⟨m,e,(reconstruct D f ivK S m b w).mpr r,t⟩
  rintro ⟨m,e,r,t⟩
  exact ⟨m,e,(reconstruct D f ivK S m b w).mp r,t⟩

end EH26.Frame.Matrix51
