module

public import Joined.TrialAggregateMoments
public import Joined.TrialCentralSplitLaw
public import Joined.TrialFixedCalibration
public import Joined.TrialRankDifference

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_private_baseline {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (hac : Disjoint A C) (hbd : Disjoint B D)
    (c : α → ℝ) (d : β → ℝ) (hc : ∑ x, c x = 0) (hd : ∑ y, d y = 0)
    (P : ℝ) (hP : 0 < P)
    (F : ℝ → ℝ → ℝ) (v : ℝ≥0) (M decay : ℝ) (hF : AllowedWeight F v M decay)
    (err : TrialOrders α β → ℝ) (E : ℝ) (hE : 0 ≤ E) :
    let s := (A.card : ℤ)+C.card
    let t := (B.card : ℤ)+D.card
    let O := trialOrdersAt α β s t
    let T := trialFixedContrast A C B D c d P 0
    (∀ p w, |(𝔼 o ∈ O, deriv (F (T p o)) w) - 1| ≤ err p) →
    (𝔼 p, err p ^ 2) ≤ E^2 →
    |𝔼 o, trialCentralWeight A C B D (trialPotential c d P F 0) o| ≤
      E * Real.sqrt (trialSliceVar s c + trialSliceVar t d) := by
  intro s t O T herr he
  let Z := trialAggregateScore c d P s t
  have hfit : TrialReadFits A B 0 0 (s+0) (t-0) := by
    have ha := card_le_univ (A ∪ C)
    have hb := card_le_univ (B ∪ D)
    rw [card_union_of_disjoint hac] at ha
    rw [card_union_of_disjoint hbd] at hb
    unfold TrialReadFits s t
    repeat' constructor <;> omega
  have hmean : (𝔼 o, trialCentralWeight A C B D (trialPotential c d P F 0) o) =
      P * (𝔼 p, 𝔼 o ∈ O, F (T p o) (-Z p)) := by
    rw [trial_central_split_law A C B D hac hbd,mul_expect]
    refine expect_congr rfl fun p _ => ?_
    rw [mul_expect]
    refine expect_congr rfl fun o ho => ?_
    have hx := trial_fixed_sum A C B D c d P 0 p o hfit (by simpa only [add_zero,sub_zero] using ho)
    simp only [add_zero,sub_zero] at hx
    simp only [trialPotential,T,trialFixedContrast,add_zero,sub_zero,Int.cast_zero,zero_div,Z,s,t,← hx]
    ring_nf
  obtain ⟨hZ,hZ₂⟩ := trial_aggregate_moments c d hc hd P s t
  have hb := trial_centered_baseline univ (fun _ => O) T Z err F (fun x => deriv (F x))
    (fun _ _ => (trial_order_preserves s t).1) hZ (fun x => (hF.2.1 x).1)
    (fun x w => (hF.2.1 x).2.differentiableAt.hasDerivAt) (fun p _ => herr p)
  have hn : 0 ≤ 𝔼 p, Z p ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ trialSliceVar s c + trialSliceVar t d := by
    have h := hn.trans_eq hZ₂
    rwa [le_div_iff₀ (by positivity : 0 < P^2),zero_mul] at h
  rw [hmean]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt hv]
  refine (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right he hn))
    (sq_nonneg P)).trans_eq ?_
  rw [show (𝔼 p, Z p ^ 2) = _ from hZ₂]
  field_simp

end Window.Pairs
