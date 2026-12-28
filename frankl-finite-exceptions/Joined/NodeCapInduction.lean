module

public import Joined.NodeCostCap

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_cap_induction {ι α : Type*} [DecidableEq ι] (internal : Finset ι)
    (size : ι → ℕ) (left right : ι → ι) (base : ι → α)
    (P : ι → α → α → α → Prop)
    (hedge : ∀ i ∈ internal, size (left i) < size i ∧ size (right i) < size i)
    (hstep : ∀ i ∈ internal, ∀ x y, ∃ z, P i x y z) :
    ∃ cap : ι → α, (∀ i ∉ internal, cap i = base i) ∧
      ∀ i ∈ internal, P i (cap (left i)) (cap (right i)) (cap i) := by
  let step (i : ι) (f : ∀ j, size j < size i → α) : α :=
    if h : i ∈ internal then
      Classical.choose (hstep i h (f _ (hedge i h).1) (f _ (hedge i h).2))
    else base i
  let cap := (measure size).wf.fix (C := fun _ => α) step
  have heq (i : ι) : cap i = step i (fun j _ => cap j) := WellFounded.fix_eq _ _ _
  refine ⟨cap,?_,?_⟩
  · intro i hi
    rw [heq];simp [step,hi]
  · intro i hi
    rw [heq i]
    simp only [step,dite_eq_left hi]
    exact Classical.choose_spec (hstep i hi _ _)

end Window.Pairs
