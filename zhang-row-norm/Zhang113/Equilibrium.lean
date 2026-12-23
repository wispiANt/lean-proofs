module

public import FixedPoint.Brouwer.Convex
public import Mathlib.Analysis.Convex.StdSimplex

@[expose] public section

/-! Copied from `Bunger/Equilibrium.lean` in our Bünger row-norm package. Only the namespace changed. -/

-- Brouwer and separation use simplices as subsets of the ambient vector space.
set_option linter.deprecated false
open Finset
namespace Zhang113

variable {S : Type} [Fintype S] [Nonempty S]

/-- At equilibrium the mean cost is no larger than any pure cost. -/
theorem equilibrium (g : (S → ℝ) → S → ℝ)
    (hg : ∀ i, ContinuousOn (fun p ↦ g p i) (stdSimplex ℝ S)) :
    ∃ p ∈ stdSimplex ℝ S, ∀ i, ∑ j, p j * g p j ≤ g p i := by
  classical
  let E := fun p : S → ℝ ↦ ∑ j, p j * g p j
  let h := fun p i ↦ max 0 (E p - g p i)
  let T := fun p ↦ ∑ i, h p i
  let F := fun p i ↦ (p i + h p i) / (1 + T p)
  have ht (p) : 0 < 1 + T p :=
    add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ ↦ le_max_left _ _)
  have hm : Set.MapsTo F (stdSimplex ℝ S) (stdSimplex ℝ S) := by
    intro p hp
    refine ⟨fun i ↦ div_nonneg (add_nonneg (hp.1 i) (le_max_left _ _)) (ht p).le, ?_⟩
    simp only [F, ← sum_div, sum_add_distrib, hp.2, T]
    exact div_self (ht p).ne'
  have he : ContinuousOn E (stdSimplex ℝ S) :=
    continuousOn_finsetSum _ fun i _ ↦ (continuous_apply i).continuousOn.mul (hg i)
  have hh (i) : ContinuousOn (fun p ↦ h p i) (stdSimplex ℝ S) :=
    continuousOn_const.sup (he.sub (hg i))
  have hc : ContinuousOn F (stdSimplex ℝ S) :=
    continuousOn_pi.mpr fun i ↦ ((continuous_apply i).continuousOn.add (hh i)).div
      (continuousOn_const.add (continuousOn_finsetSum _ fun j _ ↦ hh j)) (fun p _ ↦ (ht p).ne')
  obtain ⟨p,hp,hf⟩ := Brouwer.exists_fixedPoint (convex_stdSimplex ℝ S)
    (isCompact_stdSimplex ℝ S) (isPathConnected_stdSimplex S).nonempty hm hc
  have hz : ∑ i, h p i ^ 2 = 0 := by
    calc
      _ = ∑ i, T p * (p i * (E p - g p i)) := by
        refine sum_congr rfl fun i _ ↦ ?_
        have e : (p i + h p i) / (1 + T p) = p i := congrFun hf i
        have e' : T p * p i = h p i := by linarith [(div_eq_iff (ht p).ne').mp e]
        rw [← mul_assoc, e']
        unfold h
        rcases le_total 0 (E p - g p i) with a|a
        · rw [max_eq_right a, sq]
        · rw [max_eq_left a, zero_mul, zero_pow (by decide : 2 ≠ 0)]
      _ = 0 := by
        simp only [← mul_sum, mul_sub, sum_sub_distrib, ← sum_mul, hp.2, E, one_mul,
          sub_self]
  refine ⟨p,hp,fun i ↦ ?_⟩
  have hi := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (h p j))).mp hz i (mem_univ i)
  exact sub_nonpos.mp ((le_max_right _ _).trans (le_of_eq (sq_eq_zero_iff.mp hi)))

end Zhang113
