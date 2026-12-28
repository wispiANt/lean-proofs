module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Joined.OverlapBitLaw

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

/-- The derivative with respect to the double-label mass. -/
def jointBitSlope (x y : Bool) : ℝ := if x = y then 1 else -1

/-- Product-rule weight of a pair of fields at the disjoint law. -/
noncomputable def bitFieldSlope {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ℝ) (x y : ι → Bool) : ℝ :=
  ∑ i : ι, (∏ j ∈ univ.erase i, jointBitWeight a b 0 (x j) (y j)) * jointBitSlope (x i) (y i)

private theorem hasDerivAt_joint_weight (a b : ℝ) (x y : Bool) :
    HasDerivAt (fun t => jointBitWeight a b t x y) (jointBitSlope x y) 0 := by
  cases x <;> cases y
  · simpa [jointBitWeight,jointBitSlope] using (hasDerivAt_id (0:ℝ)).const_add (1-a-b)
  · simpa [jointBitWeight,jointBitSlope] using HasDerivAt.const_sub b (hasDerivAt_id (0:ℝ))
  · simpa [jointBitWeight,jointBitSlope] using HasDerivAt.const_sub a (hasDerivAt_id (0:ℝ))
  · simpa [jointBitWeight,jointBitSlope] using hasDerivAt_id' (0:ℝ)

/-- Pointwise product-rule identity for the entire bit law. -/
theorem hasDerivAt_bit_field {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ℝ) (x y : ι → Bool) :
    HasDerivAt (fun t => ∏ i, jointBitWeight a b t (x i) (y i)) (bitFieldSlope a b x y) 0 := by
  simpa only [bitFieldSlope, smul_eq_mul] using
    (HasDerivAt.fun_finsetProd (u := univ) (fun i _ => hasDerivAt_joint_weight a b (x i) (y i)))

/-- Differentiation commutes with any fixed finite postprocessing, including
a privately thinned test or the success indicator. -/
theorem hasDerivAt_bit_field_average {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ℝ) (F : (ι → Bool) → (ι → Bool) → ℝ) :
    HasDerivAt (fun t => ∑ x : ι → Bool, ∑ y : ι → Bool,
      (∏ i, jointBitWeight a b t (x i) (y i)) * F x y)
      (∑ x : ι → Bool, ∑ y : ι → Bool, bitFieldSlope a b x y * F x y) 0 :=
  HasDerivAt.fun_sum (fun x _ => HasDerivAt.fun_sum (fun y _ =>
    (hasDerivAt_bit_field a b x y).mul_const (F x y)))

/-- Configurations with at least two common labels have zero derivative. -/
theorem bit_field_slope_two_doubles {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ℝ) (x y : ι → Bool) {i j : ι} (hij : i ≠ j)
    (hxi : x i = true) (hyi : y i = true) (hxj : x j = true) (hyj : y j = true) :
    bitFieldSlope a b x y = 0 := by
  unfold bitFieldSlope
  refine sum_eq_zero fun z _ => ?_
  by_cases hz : i = z
  · have hmem : j ∈ (univ : Finset ι).erase z :=
      mem_erase.mpr ⟨by simpa [← hz] using hij.symm, mem_univ _⟩
    rw [prod_eq_zero hmem (by simp [hxj,hyj,jointBitWeight]), zero_mul]
  · have hmem : i ∈ (univ : Finset ι).erase z := mem_erase.mpr ⟨hz, mem_univ _⟩
    rw [prod_eq_zero hmem (by simp [hxi,hyi,jointBitWeight]), zero_mul]

/-- If just one label is double, the derivative is the probability of all
other labels at the disjoint marginal law. -/
theorem bit_field_slope_one_double {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ℝ) (x y : ι → Bool) {i : ι} (hx : x i = true) (hy : y i = true) :
    bitFieldSlope a b x y = ∏ j ∈ (univ : Finset ι).erase i,
      jointBitWeight a b 0 (x j) (y j) := by
  unfold bitFieldSlope
  rw [sum_eq_single i]
  · simp [hx,hy,jointBitSlope]
  · intro z _ hz
    have hmem : i ∈ (univ : Finset ι).erase z := mem_erase.mpr ⟨hz.symm, mem_univ _⟩
    rw [prod_eq_zero hmem (by simp [hx,hy,jointBitWeight]), zero_mul]
  · simp

end WindowSlices
