module

public import Joined.Location.EndProjectionBounds
public import Joined.Location.NaturalRankLaw
public import Joined.Location.ShiftedRankMeans

@[expose] public section

namespace Window.Location

open Finset

/-- Clamping the rank to the feasible interval extends its conditional
mean monotonically to all natural ranks. -/
noncomputable def clampedPrefixMean {L d b : ℕ} (f : Test L) (j : ℕ) : ℝ :=
  expectation (naturalRank L d b (max (d-(L-b)) (min (min b d) j))) f

theorem clamped_prefix_mean_antitone {L d b : ℕ} (hb : b ≤ L) (hd : d ≤ L)
    (f : Test L) (hf : ShiftedTest (d := d) f) :
    Antitone (clampedPrefixMean (d := d) (b := b) f) := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le hb
  intro x y hxy
  let k (j : ℕ) := max (d-N) (min (min b d) j)
  have hk (j : ℕ) : k j ≤ d ∧ k j ≤ b ∧ d-k j ≤ N := by
    have hd' : d-N ≤ b := by omega
    have h₁ : k j ≤ d := max_le (Nat.sub_le _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    have h₂ : k j ≤ b := max_le hd' (le_trans (min_le_left _ _) (min_le_left _ _))
    have h₀ : d-N ≤ k j := le_max_left _ _
    exact ⟨h₁,h₂,by omega⟩
  have h := shifted_rank_mean_antitone f hf (k x) (k y)
    (max_le_max_left _ (min_le_min_left _ hxy)) (hk y).1 (hk y).2.1 (hk x).2.2
  simpa only [clampedPrefixMean,Nat.add_sub_cancel_left,naturalRank] using h

theorem clamped_prefix_mean_eq {L d b j : ℕ} (hb : b ≤ L)
    (f : Test L) (h : (naturalRank L d b j).Nonempty) :
    clampedPrefixMean (d := d) (b := b) f j = expectation (naturalRank L d b j) f := by
  obtain ⟨X,hX⟩ := h
  obtain ⟨hD,hJ⟩ := mem_filter.mp hX
  have hXj : (X ∩ initialSegment L b).card = j := hJ
  have hXd := mem_slice.mp hD
  have hjb : j ≤ b := by
    rw [← hXj]
    have hc := card_le_card (inter_subset_right (s₁ := X) (s₂ := initialSegment L b))
    simpa only [card_initialSegment hb] using hc
  have hjd : j ≤ d := by rw [← hXj,← hXd]; exact card_le_card inter_subset_left
  have hL : d-j ≤ L-b := by
    by_contra! hh
    rw [natural_rank_impossible hb hh] at hX
    exact notMem_empty _ hX
  rw [clampedPrefixMean,min_eq_right (le_min hjb hjd),max_eq_right (by omega)]

/-- A rank multiplier factors out of its conditional sum. -/
theorem natural_rank_mean_multiplier {L d b : ℕ} (hb : b ≤ L) (f : Test L) (a : ℕ → ℝ) :
    expectation (slice L d) (fun X => a (prefixCount b X)*f X) =
      ∑ j ∈ range (d+1), naturalRankWeight L d b j*
        (a j*clampedPrefixMean (d := d) (b := b) f j) := by
  rw [← natural_rank_uniform_mean (b := b) (fun X => a (prefixCount b X)*f X)]
  apply sum_congr rfl
  intro j _
  by_cases hj : (naturalRank L d b j).Nonempty
  · rw [clamped_prefix_mean_eq hb f hj]
    congr 1
    unfold expectation
    rw [← mul_div_assoc,mul_sum]
    congr 1
    exact sum_congr rfl fun X hX => by
      change a (prefixCount b X)*f X = a j*f X
      rw [(mem_filter.mp hX).2]
  · simp [naturalRankWeight,not_nonempty_iff_eq_empty.mp hj]

end Window.Location

namespace Window.Location

open Finset

theorem natural_rank_weighted_mean {L d b : ℕ} (hb : b ≤ L) (a : ℕ → ℝ) :
    expectation (slice L d) (fun X => a (prefixCount b X)) =
      ∑ j ∈ range (d+1), naturalRankWeight L d b j*a j := by
  have h := natural_rank_mean_multiplier (d := d) hb (fun _ => 1) a
  simp only [mul_one] at h
  rw [h]
  apply sum_congr rfl
  intro j _
  by_cases hj : (naturalRank L d b j).Nonempty
  · rw [clamped_prefix_mean_eq hb _ hj]
    have hN : ((naturalRank L d b j).card:ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr hj).ne'
    simp only [expectation,sum_const,nsmul_eq_mul,mul_one,div_self hN]
  · simp [naturalRankWeight,not_nonempty_iff_eq_empty.mp hj]

theorem clamped_prefix_mean_range {L d b : ℕ} (f : Test L)
    (hf : ShiftedTest (d := d) f) (j : ℕ) :
    0 ≤ clampedPrefixMean (d := d) (b := b) f j ∧
      clampedPrefixMean (d := d) (b := b) f j ≤ 1 := by
  let T := naturalRank L d b (max (d-(L-b)) (min (min b d) j))
  change 0 ≤ expectation T f ∧ expectation T f ≤ 1
  by_cases h : T.Nonempty
  · have hTc : (0:ℝ) < T.card := by exact_mod_cast card_pos.mpr h
    have hS (X : Row L) (hX : X ∈ T) := hf.1 X (mem_filter.mp hX).1
    exact ⟨div_nonneg (sum_nonneg fun X hX => (hS X hX).1) hTc.le,
      (div_le_one hTc).mpr ((sum_le_sum fun X hX => (hS X hX).2).trans_eq (by simp))⟩
  · simp [expectation,not_nonempty_iff_eq_empty.mp h]

end Window.Location
