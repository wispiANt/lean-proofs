module

public import Joined.TrialConditionalCutoff

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_signed_marginal {α β Ω : Type*} [Fintype α] [Fintype β] [Fintype Ω] [Nonempty Ω]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h) (f : ℤ → Finset α → Finset β → Bool)
    (T : Ω → ℤ) (w z : Ω → ℝ) (x : Finset α → Finset β → ℝ)
    (W : Finset α → Finset α → Finset β → Finset β → ℝ)
    (ht : ∀ o, T o ∈ Icc l h)
    (hz : (𝔼 o, z o * w o) = trialCentral A C B D x (fun _ _ => 1) W)
    (hs : ∀ i ∈ Icc l h, (𝔼 o, cutoffDifference (T o) i * w o) =
      trialCentral A C B D (trialPrior f i) (fun _ _ => 1) W) :
    (𝔼 o, ((T o : ℝ) - z o) * w o) =
    𝔼 X ∈ (univ : Finset α).powersetCard A.card, 𝔼 U ∈ (univ : Finset β).powersetCard B.card,
      (trialConditionalCutoff l h f (fun i => (i : ℝ)) X U - x X U) *
        (𝔼 Y ∈ (univ \ X).powersetCard C.card, 𝔼 V ∈ (univ \ U).powersetCard D.card,
          W X Y U V) := by
  have he (o : Ω) : (T o : ℝ) = ∑ i ∈ Ioc l h, cutoffDifference (T o) i := by
    simpa using trial_window_weight_telescope l h (T o) hl hh
      (mem_Icc.mp (ht o)).1 (mem_Icc.mp (ht o)).2 (fun i => (i : ℝ))
  have hs' (i : ℤ) (hi : i ∈ Ioc l h) := hs i (mem_Icc.mpr
    ⟨(mem_Ioc.mp hi).1.le,(mem_Ioc.mp hi).2⟩)
  simp only [sub_mul,expect_sub_distrib,hz,he,sum_mul,expect_sum_comm]
  rw [sum_congr rfl hs']
  unfold trialCentral LastTools.smean
  simp only [trialConditionalCutoff,Int.cast_zero,Int.cast_sub,Int.cast_one,
    sub_sub_cancel,zero_add,mul_one,mul_expect,sum_mul,expect_sum_comm]
  congr 1
  · refine sum_congr rfl fun i _ => expect_congr rfl fun X _ => ?_
    rw [expect_comm]
  · refine expect_congr rfl fun X _ => ?_
    rw [expect_comm]

end Window.Pairs
