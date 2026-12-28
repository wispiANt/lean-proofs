module

public import Mathlib.Tactic
public import Joined.Inclusion
public import Joined.Window.Defs

@[expose] public section

open Finset Window Last.Lev
open scoped BigOperators

namespace WindowRanks

/-- The canonical orthogonal decomposition of a slice function, with
each component's normalized square bounded by the total square. -/
theorem slice_levels_with_energy {n k : ℕ} (g : Row n → ℝ) :
    ∃ G : ℕ → Row n → ℝ,
      (∀ j, Last.Level (univ : Row n) k j (G j)) ∧
      (∀ X ∈ slice n k, g X = ∑ j ∈ range (k+1), G j X) ∧
      (∀ j < k+1, ms (univ : Row n) k (G j) ≤ ms (univ : Row n) k g) := by
  let I : Row n := univ
  let G j := Last.Lev.ext I k (pr I k j (res I k g))
  refine ⟨G,fun j => mem_level (pr_mem _),?_,?_⟩
  · intro X hX
    change X ∈ I.powersetCard k at hX
    have h := congrArg (fun f : Last.Lev.E I k => f ⟨X,hX⟩) (pr_sum (res I k g))
    simp only [WithLp.ofLp_sum,Finset.sum_apply,res_apply] at h
    have hOne (j : ℕ) : G j X = (pr I k j (res I k g)) ⟨X,hX⟩ := by
      exact ext_apply _ hX
    simpa only [hOne] using h.symm
  · intro j hj
    rw [ms_eq,ms_split]
    have hG : res I k (G j) = pr I k j (res I k g) := by
      ext X
      rw [res_apply]
      exact ext_apply _ X.property
    change ‖res I k (G j)‖^2/(I.card.choose k : ℝ) ≤
      (∑ i ∈ range (k+1), ‖pr I k i (res I k g)‖^2)/(I.card.choose k : ℝ)
    rw [hG]
    exact div_le_div_of_nonneg_right
      (single_le_sum (fun i _ => sq_nonneg ‖pr I k i (res I k g)‖) (mem_range.mpr hj))
      (by positivity)

private theorem sqrt_expect_square_triangle {Ω : Type*} (S : Finset Ω) (f g : Ω → ℝ) :
    Real.sqrt (𝔼 x ∈ S, (f x+g x)^2) ≤
      Real.sqrt (𝔼 x ∈ S, (f x)^2) + Real.sqrt (𝔼 x ∈ S, (g x)^2) := by
  let A := 𝔼 x ∈ S, (f x)^2
  let B := 𝔼 x ∈ S, (g x)^2
  let C := 𝔼 x ∈ S, f x*g x
  have hA : 0 ≤ A := expect_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := expect_nonneg fun _ _ => sq_nonneg _
  have hC : C ≤ Real.sqrt A*Real.sqrt B := by
    have H := expect_mul_sq_le_sq_mul_sq S f g
    change C^2 ≤ A*B at H
    have hAbs : |C| ≤ Real.sqrt A*Real.sqrt B := by
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs,mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hB]
      exact H
    exact (le_abs_self C).trans hAbs
  have hS (x : Ω) : (f x+g x)^2 = (f x)^2+(g x)^2+2*(f x*g x) := by ring
  simp only [hS,expect_add_distrib,← mul_expect]
  change Real.sqrt (A+B+2*C) ≤ _
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  have hNonneg : 0 ≤ A+B+2*C := by
    have H := expect_nonneg (s := S) (fun x _ => sq_nonneg (f x+g x))
    simpa only [hS,expect_add_distrib,← mul_expect,A,B,C] using H
  rw [Real.sq_sqrt hNonneg,add_sq,Real.sq_sqrt hA,Real.sq_sqrt hB]
  linarith only [hC]

/-- Finite Minkowski in the normalized L² norm of a slice. -/
theorem sqrt_expect_square_sum {Ω I : Type*} (S : Finset Ω) (J : Finset I) (f : I → Ω → ℝ) :
    Real.sqrt (𝔼 x ∈ S, (∑ j ∈ J, f j x)^2) ≤
      ∑ j ∈ J, Real.sqrt (𝔼 x ∈ S, (f j x)^2) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert j J hj ih =>
    simp only [sum_insert hj]
    exact (sqrt_expect_square_triangle S (f j) (fun x => ∑ j ∈ J, f j x)).trans
      (add_le_add_right ih _)

end WindowRanks
