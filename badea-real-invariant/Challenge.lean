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

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- A quasinilpotent real Hilbert space operator with trivial real invariant lattice.
Its complexification has a nontrivial closed invariant subspace, but its real
commutant contains no square root of minus the identity. There are exactly two
minimal nonzero closed invariant subspaces of its complexification. -/
theorem badea_extended :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H),
      CompleteSpace H ∧ SeparableSpace H ∧ ¬ FiniteDimensional ℝ H ∧
      ∃ T : H →L[ℝ] H,
        Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0) ∧
        (∀ W : Submodule ℝ H, IsClosed (W : Set H) →
          (∀ x ∈ W, T x ∈ W) → W = ⊥ ∨ W = ⊤) ∧
        (¬ ∃ S : H →L[ℝ] H, Commute S T ∧ S ^ 2 = -1) ∧
        letI := pairModule H
        letI := pairContinuous H
        ∃ A : H × H →L[ℂ] H × H, (∀ x y, A (x,y) = (T x,T y)) ∧
          spectrum ℂ A = {0} ∧
          (∃ W : Submodule ℂ (H × H), W ≠ ⊥ ∧ W ≠ ⊤ ∧ IsClosed (W : Set (H × H)) ∧
            ∀ z ∈ W, A z ∈ W) ∧
          ∃ P N : Submodule ℂ (H × H), P ≠ N ∧
            ∀ W, MinimalInvariant A W ↔ W = P ∨ W = N := by
  sorry

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- A quasinilpotent real Hilbert space operator with trivial real invariant lattice.
Its complexification has a nontrivial closed invariant subspace, but its real
commutant contains no square root of minus the identity. -/
theorem badea :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H),
      CompleteSpace H ∧ SeparableSpace H ∧ ¬ FiniteDimensional ℝ H ∧
      ∃ T : H →L[ℝ] H,
        Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0) ∧
        (∀ W : Submodule ℝ H, IsClosed (W : Set H) →
          (∀ x ∈ W, T x ∈ W) → W = ⊥ ∨ W = ⊤) ∧
        (¬ ∃ S : H →L[ℝ] H, Commute S T ∧ S ^ 2 = -1) ∧
        letI := pairModule H
        letI := pairContinuous H
        ∃ A : H × H →L[ℂ] H × H, (∀ x y, A (x,y) = (T x,T y)) ∧
          spectrum ℂ A = {0} ∧
          ∃ W : Submodule ℂ (H × H), W ≠ ⊥ ∧ W ≠ ⊤ ∧ IsClosed (W : Set (H × H)) ∧
            ∀ z ∈ W, A z ∈ W := by
  sorry

end Badea
