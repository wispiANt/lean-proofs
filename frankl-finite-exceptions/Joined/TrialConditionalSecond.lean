module

public import Joined.TrialConditionalAverage

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_conditional_second {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h)
    (A : Finset α) (B : Finset β) (f : ℤ → Finset α → Finset β → Bool)
    (hfit : ∀ i ∈ Icc l h, TrialFits A B i) (hf : TrialRankTest l h A B f)
    (S : ℝ) (hS : 1 ≤ S) :
    let m := trialCutoffAverage A B l h f (fun i => (i.natAbs : ℝ)^16)
    0 ≤ m ∧ (𝔼 X ∈ (univ : Finset α).powersetCard A.card,
      𝔼 U ∈ (univ : Finset β).powersetCard B.card,
        (trialConditionalCutoff l h f (fun i => (i : ℝ)) X U)^2) ≤ S^2 + m/S^14 := by
  dsimp only
  have hA := powersetCard_nonempty.mpr (card_le_card (subset_univ A))
  have hB := powersetCard_nonempty.mpr (card_le_card (subset_univ B))
  rw [← trial_conditional_average l h A B f hfit]
  constructor
  · refine expect_nonneg fun X hx => expect_nonneg fun U hu => ?_
    obtain ⟨_,_,T,_,_,_,_,ht⟩ := trial_conditional_cutoff l h hl hh A B f hfit hf X U
      (mem_powersetCard.mp hx).2 (mem_powersetCard.mp hu).2
    rw [ht]
    exact expect_nonneg fun _ _ => by positivity
  simp only [expect_div]
  conv_rhs => lhs; rw [← expect_const hA (S^2), ← expect_const hB (S^2)]
  rw [← expect_add_distrib]
  refine expect_le_expect fun X hx => ?_
  rw [← expect_add_distrib]
  refine expect_le_expect fun U hu => ?_
  obtain ⟨_,_,T,_,_,_,_,ht⟩ := trial_conditional_cutoff l h hl hh A B f hfit hf X U
    (mem_powersetCard.mp hx).2 (mem_powersetCard.mp hu).2
  rw [ht,ht]
  have hj := expect_mul_sq_le_sq_mul_sq univ (fun o => (T o : ℝ)) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,expect_const univ_nonempty] at hj
  refine hj.trans ?_
  rw [expect_div]
  conv_rhs => lhs; rw [← expect_const (univ_nonempty : (univ : Finset (TrialRowOrders A B)).Nonempty) (S^2)]
  rw [← expect_add_distrib]
  refine expect_le_expect fun o _ => ?_
  rw [show ((T o).natAbs : ℝ) = |(T o : ℝ)| by rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs],← sq_abs]
  have hs : 0 < S := by linarith
  rcases le_total |(T o : ℝ)| S with he|he
  · exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
  · apply le_add_of_nonneg_of_le (sq_nonneg _)
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ |(T o : ℝ)|^2 * |(T o : ℝ)|^14 := by gcongr
      _ = _ := by ring

end Window.Pairs
