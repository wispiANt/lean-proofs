module

public import Shen.Long.Reserves.Plan
public import Shen.Long.Correction.Coordinates
public import Shen.Long.Correction.Finish
import Mathlib.Tactic.Linarith

@[expose] public section
namespace BrualdiShen.Long
open Finset Reserves Correction
variable {k n : ℕ} {A : Board (2*k) n} {G : Groups A} {C : ∀ x, Column G x}

/-- Compare directly to the exact fractional plan. Within a column each
coordinate can only have the fixed sign of its first row or be zero. -/
theorem crossing_bound (h : Balanced A) (P : Plan G C) (Q : Matching A)
    (hu : ∀ x ∉ P.split, Q.mate x = (C x).run (P.choice x)) (i j : Fin (2*k)) :
    Q.skew i j ≤ ↑((2*k)^2 : ℕ) := by
  let W := fun x => ∑ t, P.w x t * ((matching C t).weight i j x : ℝ)
  have off (x) (hx : x ∉ P.split) : W x = Q.weight i j x := by
    simp [W,P.fixed x hx,ite_mul,Matching.weight,matching,hu x hx]
    split <;> simp [*]
  have diff (x) (t) :
      (Q.weight i j x : ℝ) - ((matching C t).weight i j x : ℝ) ≤ 1 := by
    unfold Matching.weight
    rcases h.signs i x with he | he <;> split_ifs <;> norm_num [he]
  have point (x) : (Q.weight i j x : ℝ) - W x ≤ if x ∈ P.split then 1 else 0 := by
    split
    · have bound := sum_le_sum (s := univ) fun t _ =>
        mul_le_mul_of_nonneg_left (diff x t) (P.nonneg x t)
      simp only [mul_sub,sum_sub_distrib,← sum_mul,P.norm,one_mul,mul_one] at bound
      exact bound
    · rw [off _ ‹_›,sub_self]
  have sum := sum_le_sum (s := univ) (fun x _ => point x)
  rw [sum_sub_distrib,show ∑ x, W x = 0 from P.skew i j,sub_zero,← sum_filter] at sum
  simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one,
    ← Int.cast_sum] at sum
  have h' : Q.skew i j ≤ (P.split.card : ℤ) := by
    unfold Matching.skew
    exact_mod_cast sum
  exact h'.trans (Int.ofNat_le.mpr P.small.le)

theorem finish_plan (h : Balanced A) (hk : 2 ≤ k) (P : Plan G C) (Q : Matching A)
    (hu : ∀ x ∉ P.split, Q.mate x = (C x).run (P.choice x))
    (hz : internalNorm (refSide G) Q ≤ ↑(4 * internalDim k)) : Tiles A := by
  have bound (p) (hp : p ∈ crossings A G.x G.y G.ref) (b) :=
    surviving_mass (G.group p) P.split P.choice (designated C b)
      P.w P.nonneg P.norm P.fixed (P.mass p hp b)
  exact tiles_of_rounding h hk G C P.split P.choice Q P.small hu
    (fun p hp => bound p hp false) (fun p hp => bound p hp true) hz
    (fun i j _ => crossing_bound h P Q hu i j)

end BrualdiShen.Long
