module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace WindowMerge

/-- §12.1(a), the mean contribution of a single pair conditional on the
unordered labels. Here `c = sd/l` and the baseline mean is `(x+y)/2`. -/
theorem pair_orientation_mean (c x y : ℝ) :
    (1 - c*(x-y))/2*x + (1 + c*(x-y))/2*y =
      (x+y)/2 - c/2*(x-y)^2 := by
  ring

/-- §13.1, rewriting the triple density from edge times
`s, s+t` to displacements `s, t`. -/
theorem triple_orientation_kernel (κ s t x y w : ℝ) :
    (1 - κ*(s*(x-y)+(s+t)*(y-w)))/6 =
      (1 - κ*(s*(x-w)+t*(y-w)))/6 := by
  ring

private theorem positive_difference (x y : ℝ) :
    max (x-y) 0 - max (y-x) 0 = x-y := by
  rcases le_total x y with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring

/-- §13.2, exact cancellation of the alternating part of the jump kernel
over all six orientations of a triple. -/
theorem alternating_jump_cancellation (x y w : ℝ)
    (aX aY aW bX bY bW : ℝ) :
    let det := aX*bY - aY*bX + aW*(bX-bY) - (aX-aY)*bW
    max (x-y) 0 * det - max (y-x) 0 * det +
    max (y-w) 0 * det - max (w-y) 0 * det +
    max (w-x) 0 * det - max (x-w) 0 * det = 0 := by
  dsimp
  linear_combination
    (aX*bY - aY*bX + aW*(bX-bY) - (aX-aY)*bW) *
      (positive_difference x y + positive_difference y w + positive_difference w x)


/-- The mean square score gap over ordered distinct labels under the
normalization in §11. This is the scale entering the drift in §12.1(a). -/
theorem ordered_pair_gap_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ℝ) (v : ι → ℝ) (hn : 1 < (Fintype.card ι : ℝ))
    (hd : d * (∑ i, (v i)^2) = (Fintype.card ι : ℝ) - 1)
    (hv : ∑ i, v i = 0) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, (v i-v j)^2) /
      ((Fintype.card ι : ℝ) * (Fintype.card ι-1)) = 2/d := by
  classical
  let n := (Fintype.card ι : ℝ)
  have hdiag (i : ι) :
      ∑ j ∈ Finset.univ.erase i, (v i-v j)^2 = ∑ j, (v i-v j)^2 := by
    rw [← Finset.sum_erase_add Finset.univ (fun j => (v i-v j)^2) (Finset.mem_univ i)]
    simp
  have hsum : ∑ i, ∑ j, (v i-v j)^2 = 2*n * ∑ i, (v i)^2 := by
    simp_rw [show ∀ x y : ℝ, (x-y)^2=x^2+y^2-2*x*y by
      intros; ring, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hv]
    simp [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, n]
    ring
  simp_rw [hdiag]
  rw [hsum]
  have hn0 : n ≠ 0 := by dsimp [n]; linarith
  have hn1 : n-1 ≠ 0 := by dsimp [n]; linarith
  have hd0 : d ≠ 0 := by
    intro h
    exact hn1 (by simpa [h, n] using hd.symm)
  change (2*n * ∑ i, (v i)^2) / (n*(n-1)) = 2/d
  field_simp
  linear_combination hd


/-- Exact first-moment reduction of §12.1(a). Given the count, a pair's
mean square gap is `2/d`; averaging the orientation drift gives
`-s E[L]/l` for the actual, possibly truncated count distribution. -/
theorem pool_mean_of_count {ι : Type*} [Fintype ι] (weight : ι → ℝ) (count : ι → ℕ)
    (d s l : ℝ) (hd : d ≠ 0)
    (base : ι → ℝ) (gap : (i : ι) → Fin (count i) → ℝ)
    (hbase : ∑ i, weight i * base i = 0)
    (hgap : ∀ i j, gap i j = 2/d) :
    (∑ i, weight i * (base i - (s*d/l)/2 * ∑ j, gap i j)) =
      -s/l * ∑ i, weight i * (count i : ℝ) := by
  classical
  have heq (i : ι) :
      (s*d/l)/2 * (∑ j, gap i j) = (s/l) * (count i : ℝ) := by
    simp only [hgap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases hl : l = 0
    · simp [hl]
    · field_simp
  simp only [heq, mul_sub, Finset.sum_sub_distrib, hbase, zero_sub]
  simp_rw [mul_left_comm (weight _) (s/l), ← Finset.mul_sum]
  ring

end WindowMerge
