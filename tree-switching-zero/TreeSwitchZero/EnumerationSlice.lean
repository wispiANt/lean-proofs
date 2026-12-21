module

public import TreeSwitchZero.ShapeSieve
public import TreeSwitchZero.EnumerationScore

@[expose] public section


/-! An order-22 kernel test restricted to largest branch at most four.
Two is a required eigenvalue at this order. -/
namespace TreeSwitchZero.Enumeration

set_option maxHeartbeats 2500000 in
theorem short_branches :
    (generate 22 22 4).length = 1755 ∧
    ∀ t ∈ generate 22 22 4, (score (2 : ℤ) t).1 ≠ 0 := by
  decide +kernel

open Polynomial
open scoped Classical

theorem short_not_root {t : Shape} (h : t ∈ generate 22 22 4) :
    ¬ (matrix (model t)).charpoly.IsRoot (2 : ℝ) := by
  have hr : eval 2 (score (X : ℝ[X]) t).1 = (score (2 : ℝ) t).1 := by
    simpa using congrArg Prod.fst (score_map (evalRingHom (2 : ℝ)) X t)
  have hi : ((score (2 : ℤ) t).1 : ℝ) = (score (2 : ℝ) t).1 := by
    simpa using congrArg Prod.fst (score_map (Int.castRingHom ℝ) 2 t)
  rw [score_charpoly,IsRoot,hr,← hi,Int.cast_eq_zero]
  exact short_branches.2 t h

theorem reject_short {t : Shape} (h : t ∈ generate 22 22 4) : ¬ Passes 22 (model t) := by
  intro p
  obtain ⟨q,hq⟩ := at22 _ p 3
  apply short_not_root h
  rw [IsRoot,hq,eval_mul]
  norm_num [Classification.small,Polynomial.map_ofNat]

theorem generate_spec {n k d : ℕ} {t : Shape} (h : t ∈ generate d n k) :
    order t = n ∧ Sorted t ∧ largest t ≤ k := by
  induction d generalizing n k t with
  | zero => simp [generate] at h
  | succ d ih =>
    rw [generate] at h
    split at h
    · rename_i he
      obtain rfl := List.mem_singleton.mp h
      exact ⟨he.symm,trivial,Nat.zero_le _⟩
    obtain ⟨i,hi,tailA⟩ := List.mem_flatMap.mp h
    obtain ⟨a,ha,tailB⟩ := List.mem_flatMap.mp tailA
    obtain ⟨b,subB,rfl⟩ := List.mem_map.mp tailB
    obtain ⟨hb,le⟩ := List.mem_filter.mp subB
    obtain ⟨oa,sa,_⟩ := ih ha
    obtain ⟨ob,sb,_⟩ := ih hb
    have hi' := List.mem_range.mp hi
    refine ⟨?_,⟨sa,sb,of_decide_eq_true le⟩,?_⟩
    · rw [order,oa,ob]
      omega
    · change order a ≤ k
      omega

theorem largest_gt_four {t : Shape} (h : t ∈ shapes 22) (p : Passes 22 (model t)) :
    4 < largest t := by
  obtain ⟨o,s,_⟩ := generate_spec (List.mem_filter.mp h).1
  by_contra! le
  have m : t ∈ generate 22 (order t) 4 := mem_generate s o.le le
  rw [o] at m
  exact reject_short m p

end TreeSwitchZero.Enumeration
