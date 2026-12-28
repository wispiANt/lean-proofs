module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators

namespace Window.Pairs

/-- Average the local one-sided cap comparison in the repaired §31.4b
over an arbitrary finite designation law. The two contributions to the
node loss are the bottom replacement and the positive-part rank loss. -/
theorem cap_moment_increase_average {Ω : Type*} (designs : Finset Ω)
    (mass left right capped bottom rank : Ω → ℝ)
    (hmass : ∀ x ∈ designs, 0 ≤ mass x) (hunit : ∑ x ∈ designs, mass x = 1)
    (h M : ℝ) (hh : 2 ≤ h) (hM : 0 ≤ M)
    (hloss : ∀ x ∈ designs, 0 ≤ bottom x ∧ 0 ≤ rank x)
    (hlocal : ∀ x ∈ designs,
      capped x ≤ (3 / 2 : ℝ) * (left x + right x) +
        (92 / 3 : ℝ) * (M ^ (h - 1) * (bottom x + rank x)) ^ (2 / h)) :
    (∑ x ∈ designs, mass x * capped x) ≤
      (3 / 2 : ℝ) * ((∑ x ∈ designs, mass x * left x) +
        (∑ x ∈ designs, mass x * right x)) +
      (92 / 3 : ℝ) * (M ^ (h - 1) *
        ((∑ x ∈ designs, mass x * bottom x) +
          (∑ x ∈ designs, mass x * rank x))) ^ (2 / h) := by
  have hp : 0 < h := by linarith
  let loss (x : Ω) := M ^ (h - 1) * (bottom x + rank x)
  have hj :
      (∑ x ∈ designs, mass x * loss x ^ (2 / h)) ≤
        (∑ x ∈ designs, mass x * loss x) ^ (2 / h) := by
    have he := Real.concaveOn_rpow (p := 2 / h) (by positivity)
      ((div_le_one hp).mpr hh)
    simpa only [smul_eq_mul] using he.le_map_sum (t := designs) (w := mass) (p := loss)
      hmass hunit (fun x hx => show 0 ≤ loss x from
        mul_nonneg (Real.rpow_nonneg hM _) (add_nonneg (hloss x hx).1 (hloss x hx).2))
  have hsum :
      (∑ x ∈ designs, mass x * loss x) = M ^ (h - 1) *
        ((∑ x ∈ designs, mass x * bottom x) + (∑ x ∈ designs, mass x * rank x)) := by
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro x _
    dsimp only [loss]
    ring
  calc
    _ ≤ ∑ x ∈ designs, mass x * ((3 / 2 : ℝ) * (left x + right x) +
        (92 / 3 : ℝ) * loss x ^ (2 / h)) :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hlocal x hx) (hmass x hx)
    _ = (3 / 2 : ℝ) * ((∑ x ∈ designs, mass x * left x) +
        (∑ x ∈ designs, mass x * right x)) +
        (92 / 3 : ℝ) * (∑ x ∈ designs, mass x * loss x ^ (2 / h)) := by
      rw [← sum_add_distrib (f := fun x => mass x * left x), mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      ring
    _ ≤ _ := by rw [← hsum]; gcongr

end Window.Pairs
