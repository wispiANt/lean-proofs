module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Joined.WindowMerge.MergeIntegration

@[expose] public section

open MeasureTheory
open scoped BigOperators Interval

namespace WindowMerge

/-- Integration by parts along a real clipped path which is constant
between finitely many marks. The cutoff value is the left limit, and
the integral against the continuous derivative uses each interval's
constant step value. -/
theorem continuous_cutoff_jump_ibp (t f : ℕ → ℝ) (W W' : ℝ → ℝ) (n : ℕ)
    (hW : ∀ x, HasDerivAt W (W' x) x)
    (hI : ∀ j < n, IntervalIntegrable W' volume (t j) (t (j+1))) :
    W (t n)*f (n-1) =
      W (t 0)*f 0 +
      (∑ j ∈ Finset.range n, (∫ x in t j..t (j+1), W' x)*f j) +
      (∑ j ∈ Finset.range (n-1), W (t (j+1))*(f (j+1)-f j)) := by
  have hderiv (j : ℕ) (hj : j ∈ Finset.range n) :
      (∫ x in t j..t (j+1), W' x) = W (t (j+1))-W (t j) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hW x)
      (hI j (Finset.mem_range.1 hj))
  calc
    _ = W (t 0)*f 0 + (∑ j ∈ Finset.range n, (W (t (j+1))-W (t j))*f j) +
        (∑ j ∈ Finset.range (n-1), W (t (j+1))*(f (j+1)-f j)) :=
      cutoff_jump_sum (fun j => W (t j)) f n
    _ = _ := by
      congr 1
      congr 1
      exact Finset.sum_congr rfl fun j hj => congrArg (fun x => x*f j) (hderiv j hj).symm

theorem clipped_cutoff_primitive_integral (f f' : ℝ → ℝ) (b c u : ℝ) (hbc : b ≤ c) (hcu : c ≤ u)
    (hderiv : ∀ x y, IntervalIntegrable f' volume x y → (∫ s in x..y, f' s) = f y-f x)
    (hi : IntervalIntegrable f' volume b u) :
    f c = f b+∫ x in b..u, if x ≤ c then f' x else 0 := by
  have he : (fun x : ℝ => if x ≤ c then f' x else 0) = (Set.Iic c).indicator f' := rfl
  rw [he,intervalIntegral.integral_of_le (hbc.trans hcu),integral_indicator measurableSet_Iic]
  rw [Measure.restrict_restrict measurableSet_Iic]
  have hh : Set.Iic c ∩ Set.Ioc b u = Set.Ioc b c := by
    ext x
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hcu⟩⟩
  rw [hh,← intervalIntegral.integral_of_le hbc]
  have hi' : IntervalIntegrable f' volume b c :=
    hi.mono_set (by simp only [Set.uIcc_of_le hbc,Set.uIcc_of_le (hbc.trans hcu)];
                    exact Set.Icc_subset_Icc_right hcu)
  rw [hderiv b c hi']
  ring


/-- The integral of a derivative up to a clipped cutoff is its primitive
at the cutoff minus its value at the bottom. This is the first
layer-cake step in the merge integration formula. -/
theorem clipped_cutoff_primitive (f f' : ℝ → ℝ) (b c u : ℝ) (hbc : b ≤ c) (hcu : c ≤ u)
    (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (hi : IntervalIntegrable f' volume b u) :
    f c = f b+∫ x in b..u, if x ≤ c then f' x else 0 := by
  exact clipped_cutoff_primitive_integral f f' b c u hbc hcu
    (fun a b h => intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) h) hi

end WindowMerge
