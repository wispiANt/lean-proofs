module

public import EH26.Basis49Mixed

/-! The mixed formula conclusion on a copied cell, including
copies evaluated in ordered-field extensions with polynomial IVT. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Basis49
open Std Cells Natural Cell48 Valued Min47 Trajectory Gap45
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {C : Type} {M : Model C} {E : Window} {s : Support} {p : Sentence}
  {bs : List (Band M.F)} {cut : Index → Prop} {γ : List M.F}

variable {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- One extended copy works simultaneously over all preceding cuts,
for all fixed group arguments, without a nontriviality hypothesis. -/
theorem mixed_extension (copy : CopyAt M E s p bs)
    (iv : P.IVT K) (f : Map M.F K) :
    ∃ cs, Represents M.vs.length p (f.env (ctx M.r s)) cs ∧ Inside cs (M.vs.map f.map) ∧
    ∀ cut, Earlier E cut → ∀ γ, Basis (cutField M.r cut) M.vs γ →
    ∀ Y, Inside cs Y → Fixed (over f (cutField M.r cut)) (M.vs.map f.map) Y (γ.map f.map) →
    ∀ e : Env K, (∀ d i j, over f (cutField M.r cut) (e d i j)) →
    ∀ (u : Nat → Group K) (φ : Formula),
    φ.holds (Natural.value K) (binders e (M.vs.map f.map)) u ↔
      φ.holds (Natural.value K) (binders e Y) u := by
  obtain ⟨cs,rep,m,force⟩ := copy.extend M iv f
  refine ⟨cs,rep,m,fun cut early γ basis Y mem same e params u φ => ?_⟩
  have h : Fiber.Closed (cutField M.r cut) := Field47.closed _
  exact (basis.map f).mixed_cell iv (fun z => ⟨_,h.int z,f.int z⟩)
    (force cut early) m mem same params u φ

end EH26.Frame.Basis49
