module

public import Mathlib

@[expose] public section

open Filter Topology TopologicalSpace
namespace Badea

noncomputable def pairAct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℂ) (v : E × E) : E × E :=
  (c.re • v.1 - c.im • v.2, c.im • v.1 + c.re • v.2)

/-- Complex scalar action on the real coordinate model. This is kept local
because the same product type can also carry a componentwise action. -/
@[instance_reducible] noncomputable def pairModule (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Module ℂ (E × E) where
  smul := pairAct
  one_smul v := by change pairAct 1 v = v; simp [pairAct]
  zero_smul v := by change pairAct 0 v = 0; simp [pairAct]
  smul_zero c := by change pairAct c (0 : E × E) = 0; simp [pairAct]
  smul_add c v w := by
    change pairAct c (v + w) = pairAct c v + pairAct c w
    apply Prod.ext <;> simp [pairAct, smul_add] <;>
      simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc, add_comm, add_left_comm]
  add_smul c d v := by
    change pairAct (c + d) v = pairAct c v + pairAct d v
    apply Prod.ext <;> simp [pairAct, add_smul] <;>
      simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc, add_comm, add_left_comm]
  mul_smul c d v := by
    change pairAct (c * d) v = pairAct c (pairAct d v)
    apply Prod.ext <;> simp [pairAct, add_smul, sub_smul, smul_add, smul_sub, mul_smul] <;>
      simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc, add_comm, add_left_comm]

/-- Fixed complex scalars act continuously on the pair model. -/
theorem pairContinuous (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] :
    letI := pairModule H
    ContinuousConstSMul ℂ (H × H) := by
  let _ := pairModule H
  constructor
  intro z
  change Continuous (fun x : H × H =>
    (z.re • x.1 - z.im • x.2, z.im • x.1 + z.re • x.2))
  exact ((continuous_fst.const_smul _).sub (continuous_snd.const_smul _)).prodMk
    ((continuous_fst.const_smul _).add (continuous_snd.const_smul _))

/-- Minimal among the nonzero closed invariant complex subspaces. -/
def MinimalInvariant {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (U : E →L[ℂ] E) (W : Submodule ℂ E) : Prop :=
  W ≠ ⊥ ∧ IsClosed (W : Set E) ∧ (∀ z ∈ W, U z ∈ W) ∧
    ∀ V : Submodule ℂ E, V ≠ ⊥ → IsClosed (V : Set E) →
      (∀ z ∈ V, U z ∈ V) → V ≤ W → V = W

end Badea
