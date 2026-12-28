module

public import Joined.InteriorTensorProjection
public import Joined.ProjectionFormula

@[expose] public section

open Finset LastTools Last.Lev
open scoped BigOperators

namespace WindowSlices

variable {α : Type*} [DecidableEq α] {I : Finset α} {k : ℕ}

/-- Projecting an inclusion bit onto level one subtracts its slice mean. -/
theorem block_project_bit (hk : k ≤ I.card) (u : I) :
    pr I k 1 (res I k (sub {u.val})) =
      res I k (fun X => (if u.val ∈ X then 1 else 0) - (k : ℝ)/I.card) := by
  have hV : res I k (sub {u.val}) ∈ V I k 2 :=
    sub_mem (singleton_subset_iff.mpr u.property) (by simp)
  rw [pr_apply, Submodule.starProjection_eq_self_iff.mpr hV, slice_constant_projection hk]
  have he : (sub {u.val} : Finset α → ℝ) = fun X => if u.val ∈ X then 1 else 0 := by
    funext X
    simp [sub]
  rw [he,smean_mem hk u.property,← map_sub]
  rfl

/-- The centered tensor projection kills factors constant on an active block. -/
theorem block_project_constant (hk : k ≤ I.card) :
    pr I k 1 (res I k (fun _ => 1)) = 0 := by
  have hv : res I k (fun _ => 1) ∈ V I k 2 := by
    have h := sub_mem (I := I) (A := k) (j := 2) (J := ∅) (empty_subset I) (by simp)
    have he : (sub (∅ : Finset α)) = fun _ => (1 : ℝ) := by funext X; simp [sub]
    rwa [he] at h
  rw [pr_apply,Submodule.starProjection_eq_self_iff.mpr hv,slice_constant_projection hk,smean_const hk,sub_self]

theorem degree_starProjection {j : ℕ} (x : E I k) :
    (L I k j).starProjection x = pr I k j x := by
  symm
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K := L I k j) (pr_mem x) ?_).symm
  intro y hy
  rw [inner_sub_left,pr_symm,pr_of_mem hy,ite_eq_left rfl,sub_self]

end WindowSlices
