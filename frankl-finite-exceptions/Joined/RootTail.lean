module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic
public import Joined.Tree

@[expose] public section

open Finset

namespace Window.Pairs
noncomputable section

/-- The two marginal moment bounds in the repaired §31.4b suffice
for the tail of the difference of the designated sums. The law of
the two sums can be dependent. -/
theorem designation_difference_tail {Ω : Type*} (S : Finset Ω)
    (w X Y : Ω → ℝ) (hw : ∀ ω ∈ S, 0 ≤ w ω)
    (t u M₁ M₂ : ℝ) (ht : 0 ≤ t)
    (h₁ : (∑ ω ∈ S, w ω * Real.exp ((2*t) * X ω)) ≤ Real.exp M₁)
    (h₂ : (∑ ω ∈ S, w ω * Real.exp (-(2*t) * Y ω)) ≤ Real.exp M₂) :
    (∑ ω ∈ S, if u ≤ X ω - Y ω then w ω else 0) ≤
      Real.exp ((M₁ + M₂)/2 - t*u) := by
  let a (ω : Ω) := Real.sqrt (w ω) * Real.exp (t * X ω)
  let b (ω : Ω) := Real.sqrt (w ω) * Real.exp (-t * Y ω)
  have ha : (∑ ω ∈ S, a ω ^ 2) = ∑ ω ∈ S, w ω * Real.exp ((2*t)*X ω) := by
    apply sum_congr rfl
    intro ω hω
    dsimp [a]
    rw [mul_pow, Real.sq_sqrt (hw ω hω), ← Real.exp_nat_mul]
    push_cast
    congr 2; ring
  have hb : (∑ ω ∈ S, b ω ^ 2) = ∑ ω ∈ S, w ω * Real.exp (-(2*t)*Y ω) := by
    apply sum_congr rfl
    intro ω hω
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt (hw ω hω), ← Real.exp_nat_mul]
    push_cast
    congr 2; ring
  calc
    _ ≤ ∑ ω ∈ S, Real.exp (-(t*u)) * (a ω * b ω) := by
      apply sum_le_sum
      intro ω hω
      have he : Real.exp (-(t*u)) * (a ω*b ω) =
          w ω * Real.exp (t*(X ω - Y ω - u)) := by
        calc
          _ = (Real.sqrt (w ω) * Real.sqrt (w ω)) *
              (Real.exp (-(t*u)) * (Real.exp (t*X ω) * Real.exp (-t*Y ω))) := by dsimp [a,b]; ring
          _ = _ := by rw [← sq, Real.sq_sqrt (hw ω hω), ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      rw [he]
      split_ifs with hh
      · exact le_mul_of_one_le_right (hw ω hω) (by rw [Real.one_le_exp_iff]; exact mul_nonneg ht (sub_nonneg.mpr hh))
      · exact mul_nonneg (hw ω hω) (Real.exp_pos _).le
    _ ≤ Real.exp (-(t*u)) * (Real.sqrt (∑ ω ∈ S, a ω ^ 2) * Real.sqrt (∑ ω ∈ S, b ω ^ 2)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt S a b) (Real.exp_pos _).le
    _ ≤ Real.exp (-(t*u)) * (Real.sqrt (Real.exp M₁) * Real.sqrt (Real.exp M₂)) := by
      rw [ha, hb]
      gcongr
    _ = _ := by
      have hs (z : ℝ) : Real.sqrt (Real.exp z) = Real.exp (z / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
      rw [hs, hs, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

/-- The integrality step of the repaired §31.4b, fed directly with
the marginal Laplace bounds and the root failure certificate. -/
theorem root_mean_of_designation_tails {Ω : Type*} (S : Finset Ω)
    (w X Y : Ω → ℝ) (Q : Ω → ℤ) (z₀ L : ℤ)
    (hw : ∀ ω ∈ S, 0 ≤ w ω) (hmass : ∑ ω ∈ S, w ω = 1)
    (hclip : ∀ ω ∈ S, Q ω ≤ L)
    (t u M₁ M₂ : ℝ) (ht : 0 ≤ t)
    (h₁ : (∑ ω ∈ S, w ω * Real.exp ((2*t) * X ω)) ≤ Real.exp M₁)
    (h₂ : (∑ ω ∈ S, w ω * Real.exp (-(2*t) * Y ω)) ≤ Real.exp M₂)
    (hcert : ∀ ω ∈ S, z₀ ≤ Q ω → u ≤ X ω - Y ω)
    (hU : 0 ≤ (L : ℝ) - z₀ + 1)
    (hsmall : ((L : ℝ) - z₀ + 1) * Real.exp ((M₁ + M₂)/2 - t*u) ≤ 1) :
    ∑ ω ∈ S, w ω * (Q ω : ℝ) ≤ z₀ := by
  have hEvent :
      (∑ ω ∈ S, if z₀ ≤ Q ω then w ω else 0) ≤
        ∑ ω ∈ S, if u ≤ X ω - Y ω then w ω else 0 := by
    apply sum_le_sum
    intro ω hω
    by_cases H : z₀ ≤ Q ω
    · simp [H, hcert ω hω H]
    · simp only [H, ite_false]
      split_ifs
      · exact hw ω hω
      · rfl
  have htail := hEvent.trans (designation_difference_tail S w X Y hw t u M₁ M₂ ht h₁ h₂)
  exact root_mean_of_integral_tail S w Q z₀ L hw hmass hclip
    ((mul_le_mul_of_nonneg_left htail hU).trans hsmall)

end
end Window.Pairs
