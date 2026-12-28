module

public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem pair_convex_centered (m h : ℝ) (hh : 1 ≤ h) :
    Monotone (fun i : ℤ => |((i+1:ℤ):ℝ)-m|^h - |(i:ℝ)-m|^h) := by
  have hf : ConvexOn ℝ Set.univ (fun x : ℝ => |x|^h) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    have h₀ := (convexOn_rpow hh).2 (Set.mem_Ici.mpr (abs_nonneg x))
      (Set.mem_Ici.mpr (abs_nonneg y)) ha hb hab
    simp only [smul_eq_mul] at h₀ ⊢
    apply le_trans _ h₀
    apply Real.rpow_le_rpow (abs_nonneg _) _ (by linarith)
    simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*x) (b*y)
  apply monotone_int_of_le_succ
  intro i
  have ht := hf.slope_mono_adjacent (Set.mem_univ ((i:ℝ)-m)) (Set.mem_univ (((i:ℝ)-m+1)+1))
    (show (i:ℝ)-m < i-m+1 by linarith) (by linarith)
  simpa only [Int.cast_add,Int.cast_one,add_sub_right_comm _ (1:ℝ) m,add_sub_cancel_left,div_one]
    using ht

end Window.Pairs
