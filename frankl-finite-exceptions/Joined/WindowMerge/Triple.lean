module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- Uniform mean of the merge kernel over ordered distinct labels. -/
def tripleMean {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) : ℝ :=
  let n := (Fintype.card ι : ℝ)
  (∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
    (max (v i - v j) 0)^2 * (v j - v k)) / (n * (n - 1) * (n - 2))

/-- The unordered sum of cubed differences is half the ordered sum. -/
def scoreJ {ι : Type*} [Fintype ι] (r : ℝ) (v : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, |v i - v j|^3) / (2 * r * Fintype.card ι)

def scoreM {ι : Type*} [Fintype ι] (r : ℝ) (v : ι → ℝ) : ℝ :=
  (∑ i, v i ^ 3) / r

private theorem orientationSum (n x y : ℝ) :
    (max (x-y) 0)^2 * ((n-2)*y+x+y) +
      (max (y-x) 0)^2 * ((n-2)*x+y+x) =
    n / 2 * ((x-y)^2 * (x+y)) - (n-2)/2 * |x-y|^3 := by
  rcases le_total x y with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
        abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
        abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private theorem pairSum {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (hv : ∑ i, v i = 0) :
    ∑ i, ∑ j, (v i - v j)^2 * (v i + v j) =
      2 * Fintype.card ι * ∑ i, v i ^ 3 := by
  simp_rw [show ∀ x y : ℝ, (x-y)^2*(x+y)=x^3+y^3-(x^2*y+y^2*x) by
    intros; ring, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hv]
  simp [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  ring_nf
  simp [hv]

/-- §15.1. The normalization `n = rd` is the only relation between the
cardinality and the factors used in the paper's definitions of `M` and `J`. -/
theorem triple_average {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r d : ℝ) (v : ι → ℝ) (hn : 2 < (Fintype.card ι : ℝ))
    (hrd : (Fintype.card ι : ℝ) = r * d) (hv : ∑ i, v i = 0) :
    d * tripleMean v =
      (Fintype.card ι : ℝ) / (2 * (Fintype.card ι - 1)) *
        ((Fintype.card ι : ℝ) / (Fintype.card ι - 2) * scoreM r v - scoreJ r v) := by
  classical
  let n := (Fintype.card ι : ℝ)
  let f (i j : ι) := (max (v i - v j) 0)^2 * ((n-2)*v j+v i+v j)
  have inner (i j : ι) (hj : j ∈ Finset.univ.erase i) :
      ∑ k ∈ (Finset.univ.erase i).erase j, (max (v i - v j) 0)^2 * (v j - v k) =
        f i j := by
    have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ _
    have hcard : (((Finset.univ.erase i).erase j).card : ℝ) = n - 2 := by
      have h1 : (((Finset.univ.erase i).erase j).card : ℝ) + 1 =
          ((Finset.univ.erase i).card : ℝ) := by
        exact_mod_cast Finset.card_erase_add_one hj
      have h2 : ((Finset.univ.erase i).card : ℝ) + 1 = n := by
        dsimp [n]
        exact_mod_cast Finset.card_erase_add_one hi
      linarith
    have hsum : ∑ k ∈ (Finset.univ.erase i).erase j, v k = -v i - v j := by
      have h1 := Finset.sum_erase_add _ v hj
      have h2 := Finset.sum_erase_add _ v hi
      change (∑ k, v k) = 0 at hv
      linarith
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      hcard, hsum, f]
    ring
  have hraw :
      (∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        (max (v i - v j) 0)^2 * (v j - v k)) = ∑ i, ∑ j, f i j := by
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = ∑ j ∈ Finset.univ.erase i, f i j := Finset.sum_congr rfl (inner i)
      _ = ∑ j, f i j := by
        rw [← Finset.sum_erase_add Finset.univ (f i) (Finset.mem_univ i)]
        simp [f]
  have hsym :
      2 * (∑ i, ∑ j, f i j) =
        n^2 * (∑ i, v i^3) - (n-2)/2 * (∑ i, ∑ j, |v i-v j|^3) := by
    calc
      _ = ∑ i, ∑ j, (f i j + f j i) := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun i j => f j i)]
        ring
      _ = _ := by
        simp_rw [f, orientationSum n _ _, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [pairSum v hv]
        change n / 2 * (2*n * ∑ i, v i^3) - _ = _
        ring
  have hn₀ : n ≠ 0 := by dsimp [n]; linarith
  have hn₁ : n - 1 ≠ 0 := by dsimp [n]; linarith
  have hn₂ : n - 2 ≠ 0 := by dsimp [n]; linarith
  have hr : r ≠ 0 := by
    intro h; apply hn₀; simpa [n, h] using hrd
  change d * ((∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
    (max (v i - v j) 0)^2 * (v j - v k)) / (n * (n-1) * (n-2))) =
      n / (2*(n-1)) * (n / (n-2) * ((∑ i, v i^3)/r) -
        (∑ i, ∑ j, |v i-v j|^3)/(2*r*n))
  rw [hraw, show (∑ i, ∑ j, f i j) =
    (n^2 * (∑ i, v i^3) - (n-2)/2 * (∑ i, ∑ j, |v i-v j|^3)) / 2 by linarith]
  have heq : d * r = n := by simpa [n, mul_comm] using hrd.symm
  field_simp
  linear_combination heq * (2 * n^2 * (∑ i, v i^3) -
    (n-2) * (∑ i, ∑ j, |v i-v j|^3))

end

end WindowMerge
