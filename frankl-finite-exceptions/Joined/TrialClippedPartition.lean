module

public import Joined.TrialSuccessTail

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_clipped_partition (a b z X Y : ℤ)
    (hX : X ∈ Icc a b) (hY : Y ∈ Icc a b) (hz : a+a ≤ z) :
    z-X ≤ Y ↔ ∃ i ∈ Icc a b, z-i ∈ Icc a b ∧ i ≤ X ∧ z-i ≤ Y := by
  simp only [mem_Icc] at *
  constructor
  · intro h
    refine ⟨min X (z-a), ?_⟩
    omega
  · rintro ⟨i,_,_,_,_⟩
    omega

theorem clipped_support {a b X : ℤ} (ha : a ≤ 0) (hb : 0 ≤ b) (hx : X ∈ Icc a b) :
    cutoffSupport X ⊆ Ioc a b := by
  intro i hi
  simp only [cutoffSupport,mem_Ioc,mem_Icc] at *
  omega

theorem clipped_survival {a b Y : ℤ} (ha : a ≤ 0) (hb : 0 ≤ b) (hy : Y ∈ Icc a b)
    (j : ℤ) (hj : j ∉ Ioc a b) :
    centeredSurvival (fun t => decide (t ≤ Y)) j = 0 := by
  simp only [mem_Icc,mem_Ioc] at hy hj
  simp only [centeredSurvival,baseline,decide_eq_true_eq]
  split_ifs <;> first | exact sub_self _ | omega

end Window.Pairs
