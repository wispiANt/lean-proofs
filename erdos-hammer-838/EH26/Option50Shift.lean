module

public import EH26.Option50Compact

/-! Specification of the option embeddings. Their domains include
the entire minimized field. The equalities with the original embedding
fix the inputs to every cell, and identify the alternative column. -/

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

variable {K : Type} [Lean.Grind.Field K] [LT K]

structure Shift (D : Ready P) (i : Index) (b : B) (f φ : Map P.N.F K) : Prop where
  base : ∀ a k, φ.map (P.N.r.base a k) = f.map (P.N.r.base a k)
  X : ∀ x, x ≤ (D.blocks.plan.slot i).a ∨ (D.blocks.plan.slot i).b ≤ x →
    ∀ k, φ.map (P.N.r.X x k) = f.map (P.N.r.X x k)
  Z : ∀ x, x ≤ (D.blocks.plan.slot i).a →
    ∀ k, φ.map (P.N.r.Z x k) = f.map (P.N.r.Z x k)
  moveX : ∀ k, φ.map (P.N.r.X (D.blocks.plan.alt i b) k) =
    f.map (P.N.r.X (D.blocks.plan.visit i) k)
  moveZ : ∀ k, φ.map (P.N.r.Z (D.blocks.plan.alt i b) k) =
    f.map (P.N.r.Z (D.blocks.plan.visit i) k)
  unchanged : b = P.N.r.color i → φ = f

abbrev rows (P : Placed s l c v iv J deg) (f : Map P.N.F K) := data (transport f P.N.r [])
abbrev point (P : Placed s l c v iv J deg) (f : Map P.N.F K) := P.N.vs.map f.map
abbrev table (D : Ready P) (f : Map P.N.F K) := f.map ∘ D.a

theorem map_env {C E : Type} [Lean.Grind.Field E] [LT E] (f : Map E K) (r : World C E)
    (ys : List E) (is : List Index) :
    f.env (env r ys is) = env (transport f r []) (ys.map f.map) is := by
  funext d i j
  match d with
  | 0 =>
    simp only [Field.Embedding.env,env,List.getElem?_map]
    cases ys[j]? with
    | none => exact Review49.map_zero f
    | some => rfl
  | 1 | 2 => exact rows_map _ _ _ _ _
  | 3 => rfl
  | _+4 => exact Review49.map_zero f

namespace Shift
variable {D : Ready P} {i : Index} {b : B} {f φ : Map P.N.F K} (h : Shift D i b f φ)

theorem support (D : Ready P) (i : Index) (k : Option Index) (x : Index)
    (m : x ∈ positions (D.blocks.support k)) : x ≤ (D.blocks.plan.slot i).a :=
  Std.le_of_lt (Lean.Grind.Preorder.lt_trans ((D.blocks.plan.reserved k).incl (D.blocks.here k x m)).2
    (Lean.Grind.Preorder.lt_trans D.blocks.plan.ba (D.blocks.plan.localSlot i).1))

theorem reference (D : Ready P) (i : Index) (b : B) :
    D.blocks.plan.ref b < (D.blocks.plan.slot i).a :=
  Lean.Grind.Preorder.lt_trans (D.blocks.plan.reference b).1.2 (Lean.Grind.Preorder.lt_trans D.blocks.plan.rb
    (Lean.Grind.Preorder.lt_trans D.blocks.plan.reserve.lt (Lean.Grind.Preorder.lt_trans D.blocks.plan.ba (D.blocks.plan.localSlot i).1)))

include h

theorem context (k : Option Index) :
    φ.env (ctx P.N.r (D.blocks.support k)) = f.env (ctx P.N.r (D.blocks.support k)) := by
  have zero : φ.map 0 = f.map 0 := (Review49.map_zero _).trans (Review49.map_zero _).symm
  funext d a j
  simp only [Field.Embedding.env,ctx,Data.ctx,data]
  match d with
  | 0 | 1 | _+6 => exact zero
  | 2 => exact h.base a j
  | 3 | 4 | 5 =>
    simp only [Data.rows]
    split
    all_goals first
      | exact zero
      | exact h.X _ (.inl (support D i k _ (List.mem_append_left _ (List.mem_of_getElem? (by assumption))))) _
      | exact h.X _ (.inl (support D i k _ (List.mem_append_right _ (List.mem_of_getElem? (by assumption))))) _
      | exact h.Z _ (support D i k _ (List.mem_append_right _ (List.mem_of_getElem? (by assumption)))) _

theorem before {x : Index} (m : x ≤ (D.blocks.plan.slot i).a) :
    P.layout.vector (rows P φ) x = P.layout.vector (rows P f) x := by
  have e : (rows P φ).X x = (rows P f).X x := funext (h.X _ (.inl m))
  have g : (rows P φ).Z x = (rows P f).Z x := funext (h.Z _ m)
  funext j
  simp only [Seed48.Layout.vector,e,g]

theorem pivot :
    P.layout.vector (rows P φ) (D.blocks.plan.alt i b) =
    P.layout.vector (rows P f) (D.blocks.plan.visit i) := by
  have e : (rows P φ).X (D.blocks.plan.alt i b) = (rows P f).X (D.blocks.plan.visit i) :=
    funext h.moveX
  have g : (rows P φ).Z (D.blocks.plan.alt i b) = (rows P f).Z (D.blocks.plan.visit i) :=
    funext h.moveZ
  funext j
  simp only [Seed48.Layout.vector,e,g]

variable [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]

theorem inside (ivK : EH26.Sweep.Scalar.Field.Uni.P.IVT K) (k : Option Index)
    {bs : List (Band K)}
    (rep : Represents P.N.vs.length D.blocks.formula (f.env (ctx P.N.r (D.blocks.support k))) bs) :
    Inside bs (point P φ) := by
  apply (rep.2.2 _ (List.length_map _)).mpr
  rw [← h.context]
  exact (map_test P.N.iv ivK φ _ _ _).mpr
    (((D.blocks.copy k).rep.2.2 _ rfl).mp (D.blocks.copy k).inside)

end Shift

end EH26.Frame.Option50
