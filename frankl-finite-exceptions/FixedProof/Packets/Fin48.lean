module

public import FixedProof.Packets.Proj

@[expose] public section

/-!
# Step (8): the inequality for a fixed grid
-/

open Finset LastTools

namespace Packets
namespace World
variable {r : ℕ} [NeZero r] {X : World r} {ϑ : ℝ}

/-- the error constant -/
noncomputable def cX (r : ℕ) : ℝ := r ^ 3 * c9 r + r * c6 r + r ^ 3 * cM r + 4 * r ^ 3 * (cA r + cZ r) + r * cL r
/-- the constant that is absorbed -/
noncomputable def cY (r : ℕ) : ℝ := r ^ 2 * cM r + 4 * r ^ 2 * cA r

lemma cA_nonneg : 0 ≤ cA r := by have := cG_ge; have := cK_ge; unfold cA; positivity
lemma cM_nonneg : 0 ≤ cM r := by have := cT_nonneg (r := r); unfold cM; positivity
lemma cZ_nonneg : 0 ≤ cZ r := by have := cG_ge; unfold cZ; positivity
lemma cL_nonneg : 0 ≤ cL r := by
  have := cT_nonneg (r := r); have := cG_ge; have := c7_nonneg (r := r); unfold cL; positivity
lemma cY_nonneg : 0 ≤ cY r := by have := cM_nonneg (r := r); have := cA_nonneg (r := r); unfold cY; positivity

/-- **The inequality on the grid** -/
theorem grid_ineq {D : Fin r → Finset (X.ι → Fin r)} (h : ∀ j, X.Test ϑ (D j)) (hf : X.Forbidden D) (hϑ : 60 * cY r * ϑ ≤ 1) :
    1 / 60 * ∑ j, X.Dm (D j) + 4 * r ^ 2 * ϑ * X.h0 0 * ∑ j, um (X.df (D j)) ≤
      r ^ 2 * cM r * ∑ j, degOne (X.df (D j)) + cX r * X.τ := by
  have hr := X.r3; have hτ := X.τ_pos
  have h0 : 0 ≤ ϑ := (h 0).h0
  have h1 : ϑ ≤ 1 := (h 0).h1
  have hC := ineqC h hf
  have a1 : ∑ j, X.Dm (D j) ≤ 15 * ∑ j, X.E (fun ω => X.Zj (D j) j ω ^ 2) + r * (cL r * X.τ) := by
    refine (sum_le_sum fun j _ => (h j).lower j).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum]; simp
  have a2 : ∑ j, degOne (X.zeta (D j) j) ≤ cM r * (∑ j, degOne (X.df (D j)) + ϑ * ∑ j, X.Dm (D j) + r * X.τ) := by
    refine (sum_le_sum fun j _ => (h j).low j).trans (le_of_eq ?_)
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum]; simp
  have a3 : -∑ j, X.E (X.t (D j) j) ≤ -(X.h0 0 * ∑ j, um (X.df (D j))) + (cA r * (ϑ * ∑ j, X.Dm (D j) + r * X.τ) + r * (cZ r * X.τ)) := by
    have k : ∀ j, -X.E (X.t (D j) j) ≤ -(X.h0 0 * um (X.df (D j))) + (cA r * (ϑ * X.Dm (D j) + X.τ) + cZ r * X.τ) := fun j => by
      have e1 := (abs_le.1 ((h j).mean_sub j)).1
      have e2 := (abs_le.1 (t0_mean (X := X) j)).1
      rw [X.E_sub] at e1; linarith
    have := sum_le_sum fun j (_ : j ∈ univ) => k j
    rw [sum_neg_distrib] at this
    refine this.trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum]; simp
  set SD := ∑ j, X.Dm (D j)
  set SO := ∑ j, degOne (X.df (D j))
  set SU := ∑ j, um (X.df (D j))
  have D0 : 0 ≤ SD := sum_nonneg fun _ _ => Dm_nonneg
  have hA := cA_nonneg (r := r); have hM := cM_nonneg (r := r); have hZ := cZ_nonneg (r := r); have hL := cL_nonneg (r := r)
  have b2 := mul_le_mul_of_nonneg_left a2 (by positivity : (0 : ℝ) ≤ r ^ 2)
  have b3 := mul_le_mul_of_nonneg_left a3 (by positivity : (0 : ℝ) ≤ 4 * r ^ 2 * ϑ)
  have b4 : 4 * r ^ 2 * ϑ * (cA r * (ϑ * SD + r * X.τ) + r * (cZ r * X.τ)) ≤ 4 * r ^ 2 * cA r * ϑ * SD + 4 * r ^ 3 * (cA r + cZ r) * X.τ := by
    have : 4 * r ^ 2 * ϑ * (cA r * (ϑ * SD + r * X.τ) + r * (cZ r * X.τ)) =
        4 * r ^ 2 * cA r * ϑ * SD * ϑ + 4 * r ^ 3 * (cA r + cZ r) * X.τ * ϑ := by ring
    rw [this]
    exact add_le_add (mul_le_of_le_one_right (by positivity) h1) (mul_le_of_le_one_right (by positivity) h1)
  have b5 := mul_le_mul_of_nonneg_right hϑ D0
  have b6 : (0 : ℝ) ≤ r * (cL r * X.τ) := by positivity
  have e : 60 * cY r * ϑ * SD = 60 * (r ^ 2 * cM r * ϑ * SD) + 60 * (4 * r ^ 2 * cA r * ϑ * SD) := by unfold cY; ring
  rw [e] at b5
  unfold cX; linarith

end World
end Packets
