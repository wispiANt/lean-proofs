module

public import EH26.Basis49Copy
public import EH26.Value49

/-! The sign and valuation consequence on every incoming cell,
including new points in extensions. Only the fixed representatives are
tested for equal value. The polynomial afterwards is arbitrary. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Move49
open Std Trajectory Gap45 Min47 Cell48 Place49 Cells Natural Basis49
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {C F K : Type} [Lean.Grind.Field F] [LT F] [Lean.Grind.Field K] [LT K]

def Expr.evalOver (f : Map F K) (ys : List K) : Expr F → K
  | coeff c => f.map c
  | coord i => ys[i]?.getD 0
  | add a b => a.evalOver f ys + b.evalOver f ys
  | mul a b => a.evalOver f ys * b.evalOver f ys

theorem Expr.along (f : Map F K) (xs : List F) (ys : List K) {A : F → Prop}
    (e : Expr F) (h : ∀ c ∈ e.coeffs, A c) :
    Tracks (over f A) (xs.map f.map) ys (f.map (e.apply xs)) (e.evalOver f ys) := by
  induction e with
  | coeff x => exact .const ⟨x,h x (.head _),rfl⟩
  | coord i =>
    have m : f.map (xs[i]?.getD 0) = (xs.map f.map)[i]?.getD 0 := by
      rw [List.getElem?_map]
      cases xs[i]? with
      | none => exact (mapped f).zero
      | some x => rfl
    rw [apply,m]
    exact .coord i
  | add a b u v =>
    rw [apply,show ∀ x y, f.map (x+y) = f.map x + f.map y from f.add]
    exact .add (u (fun c m => h c (List.mem_append_left _ m)))
      (v (fun c m => h c (List.mem_append_right _ m)))
  | mul a b u v =>
    rw [apply,show ∀ x y, f.map (x*y) = f.map x * f.map y from f.mul]
    exact .mul (u (fun c m => h c (List.mem_append_left _ m)))
      (v (fun c m => h c (List.mem_append_right _ m)))

variable [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]
  {M : Model C} (V : Range M) (A : Arrangement M V.J)

def Range.agrees (f : Map M.F K) (ys : List K) :=
  ∀ e ∈ V.es, val (f.map (e.apply M.vs)) = val (e.evalOver f ys)

def Transfers (M : Model C) (f : Map M.F K) (p : Index → Prop) (ys : List K) :=
  (∀ x y, Tracks (over f (cutField M.r p)) (M.vs.map f.map) ys x y →
    sg x = sg y ∧ val x = val y) ∧
  ∀ e : Env K, (∀ d i j, over f (cutField M.r p) (e d i j)) →
    ∀ (u : Nat → Group K) (φ : Valued.Formula),
      φ.holds (Natural.value K) (binders e (M.vs.map f.map)) u ↔
        φ.holds (Natural.value K) (binders e ys) u

theorem incoming (iv : P.IVT K) (f : Map M.F K) :
    ∃ bs : Option Index → List (Band K), ∀ k,
      Represents M.vs.length A.formula (f.env (ctx M.r (A.support k))) (bs k) ∧
      Inside (bs k) (M.vs.map f.map) ∧
      ∀ i, Incoming i k → ∃ p, Gap p ∧ Within p V.J ∧
        (∀ x ∈ positions (A.support (some i)), p x) ∧
        (∀ b, p (A.plan.ref b)) ∧
        ∀ ys, Inside (bs k) ys → V.agrees f ys → Transfers M f p ys := by
  obtain ⟨bs,h⟩ := A.extend iv f
  refine ⟨bs,fun k => ⟨(h k).1,(h k).2.1,fun i ki => ?_⟩⟩
  obtain ⟨p,g,w,l,r,force⟩ := (h k).2.2 i ki
  refine ⟨p,g,w,l,r,fun ys m stable => ?_⟩
  have b := V.basis p g w
  have cl : Fiber.Closed (cutField M.r p) := Field47.closed _
  have fix : Basis49.Fixed (over f (cutField M.r p)) (M.vs.map f.map) ys
      ((V.es.map (Expr.apply M.vs)).map f.map) := by
    intro z hz
    obtain ⟨a,u,rfl⟩ := List.mem_map.mp hz
    obtain ⟨e,v,rfl⟩ := List.mem_map.mp u
    refine ⟨_,e.along f _ _ ?_,stable e v⟩
    exact fun c hc => Field47.nested (data M.r) (fun j b => w.1 j (le_of_lt (V.early j b)))
      c (V.coeff c (List.mem_flatMap.mpr ⟨e,v,hc⟩))
  exact ⟨fun _ _ t => b.extend_cell f cl force (h k).2.1 m fix t,
    fun _ params u φ => (b.map f).mixed_cell iv (fun z => ⟨_,cl.int z,f.int z⟩)
      force (h k).2.1 m fix params u φ⟩

end EH26.Frame.Move49
