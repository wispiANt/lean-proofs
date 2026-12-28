module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Basic.Real.Basic

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

/-- Conjugate a fixed block operator by every element of the finite label
permutation group, and sum the conjugates. -/
noncomputable def blockConjugationSum {G E : Type*} [Group G] [Fintype G]
    [AddCommMonoid E] [Module ℝ E]
    (ρ : G → E →ₗ[ℝ] E) (B : E →ₗ[ℝ] E) : E →ₗ[ℝ] E :=
  ∑ g, (ρ g⁻¹).comp (B.comp (ρ g))

/-- The finite conjugation sum commutes with relabeling. The uniform
conjugation average used for the block projection has the same property. -/
theorem block_conjugation_sum_equivariant {G E : Type*} [Group G] [Fintype G]
    [AddCommMonoid E] [Module ℝ E]
    (ρ : G → E →ₗ[ℝ] E) (hρ : ∀ g h, ρ (g*h) = (ρ g).comp (ρ h))
    (B : E →ₗ[ℝ] E) (e : G) (v : E) :
    blockConjugationSum ρ B (ρ e v) = ρ e (blockConjugationSum ρ B v) := by
  classical
  have hmul (g h : G) (x : E) : ρ (g*h) x = ρ g (ρ h x) :=
    DFunLike.congr_fun (hρ g h) x
  simp only [blockConjugationSum, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  refine Fintype.sum_equiv (Equiv.mulRight e) _ _ fun g => ?_
  have he : e * (g*e)⁻¹ = g⁻¹ := by simp
  change ρ g⁻¹ (B (ρ g (ρ e v))) = ρ e (ρ ((g*e)⁻¹) (B (ρ (g*e) v)))
  rw [← hmul, ← hmul, he]

end WindowSlices
