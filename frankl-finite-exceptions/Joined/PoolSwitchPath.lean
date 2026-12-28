module

public import Joined.PoolPathPrefix

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

theorem trace_reward_take_le {Ω : Type*} {n : ℕ} (cost : ∀ i, (Fin i → Ω) → Ω → ℝ)
    (hn : ∀ i h o, 0 ≤ cost i h o) (x : Fin n → Ω) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    traceReward cost i (traceTake x i (hij.trans hj)) ≤ traceReward cost j (traceTake x j hj) := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ j ih =>
    by_cases he : i = j+1
    · subst i
      rfl
    · rw [trace_take_snoc x hj, traceReward, Fin.init_snoc, Fin.snoc_last]
      exact (ih (by omega) (by omega)).trans (le_add_of_nonneg_right (hn _ _ _))

theorem pool_historical_difference {M : ℕ} (initial : PoolCounts) (R : ℝ) (h : Fin M → PoolStepOutcome)
    {i : ℕ} (hi : i ≤ M) (hbefore : ∀ j (hj : j < i), (poolHistoryState initial R j
      (traceTake h j (hj.le.trans hi))).switch R = false)
    (heq : initial.original = initial.selected)
    (hx : membershipCount (Prod.fst ∘ traceTake h i hi) ≤ initial.original)
    (hy : membershipCount (selectedMembership ∘ Prod.snd ∘ traceTake h i hi) ≤ initial.selected) :
    ((poolHistoryState initial R i (traceTake h i hi)).selected : ℝ) -
        (poolHistoryState initial R i (traceTake h i hi)).original ≤
      traceReward (poolEarlyMiss initial R) i (traceTake h i hi) := by
  rw [pool_history_selected, pool_history_original, Nat.cast_sub hy, Nat.cast_sub hx, heq]
  simp only [sub_sub_sub_cancel_left, trace_reward_take, membershipCount, Nat.cast_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  have hs := hbefore j j.isLt
  dsimp only [poolEarlyMiss, Function.comp_apply, traceTake] at *
  simp only [hs, true_and]
  have hs (o : PoolStepOutcome) :
      ((if o.1 then 1 else 0 : ℕ) : ℝ) -
        ((if selectedMembership o.2 then 1 else 0 : ℕ) : ℝ) ≤
          (if isPoolMiss o then 1 else 0 : ℝ) := by
    rcases o with ⟨x,y⟩
    cases x <;> fin_cases y <;> norm_num [selectedMembership, isPoolMiss]
  exact hs _

theorem pool_early_miss_nonnegative (initial : PoolCounts) (R : ℝ) (i : ℕ)
    (h : Fin i → PoolStepOutcome) (o : PoolStepOutcome) : 0 ≤ poolEarlyMiss initial R i h o := by
  unfold poolEarlyMiss
  split <;> norm_num

theorem pool_misses_split {M : ℕ} (initial : PoolCounts) (R : ℝ) (h : Fin M → PoolStepOutcome)
    {i : ℕ} (hi : i ≤ M) (hbefore : ∀ j (hj : j < i), (poolHistoryState initial R j
      (traceTake h j (hj.le.trans hi))).switch R = false)
    (hrank : membershipCount (Prod.fst ∘ h) = initial.original) :
    (membershipCount (isPoolMiss ∘ h) : ℝ) ≤
      traceReward (poolEarlyMiss initial R) M h +
        (poolHistoryState initial R i (traceTake h i hi)).original := by
  have hdecomp := trace_take_last_count isPoolMiss h hi
  have horig := trace_take_last_count Prod.fst h hi
  rw [hrank] at horig
  have htail : membershipCount (fun j : Fin (M-i) => isPoolMiss (h ⟨i+j,by omega⟩)) ≤
      membershipCount (fun j : Fin (M-i) => (h ⟨i+j,by omega⟩).1) := by
    apply sum_le_sum
    intro j _
    have hl (x : PoolStepOutcome) : (if isPoolMiss x then 1 else 0 : ℕ) ≤
        (if x.1 then 1 else 0 : ℕ) := by
      rcases x with ⟨b,r⟩
      cases b <;> fin_cases r <;> simp [isPoolMiss]
    exact hl _
  have hprefix : (membershipCount (isPoolMiss ∘ traceTake h i hi) : ℝ) =
      traceReward (poolEarlyMiss initial R) i (traceTake h i hi) := by
    simp only [trace_reward_take, membershipCount, Nat.cast_sum, poolEarlyMiss, Function.comp_apply]
    apply sum_congr rfl
    intro j _
    rw [hbefore j j.isLt]
    simp [traceTake]
    split <;> simp_all
  rw [hdecomp, Nat.cast_add, hprefix, pool_history_original,
    show initial.original - membershipCount (Prod.fst ∘ traceTake h i hi) =
      membershipCount (fun j : Fin (M-i) => (h ⟨i+j,by omega⟩).1) by omega]
  apply add_le_add _ (by exact_mod_cast htail)
  have he : traceTake h M le_rfl = h := rfl
  simpa only [he] using trace_reward_take_le (poolEarlyMiss initial R)
    (pool_early_miss_nonnegative initial R) h hi le_rfl

theorem pool_switch_false_before {M : ℕ} (initial : PoolCounts) (R : ℝ)
    (h : Fin M → PoolStepOutcome) {i : ℕ} (hi : i ≤ M) (hin : initial.switched = false)
    (hbefore : ∀ j (hj : j < i),
      (poolHistoryState initial R j (traceTake h j (hj.le.trans hi))).switch R = false) :
    (poolHistoryState initial R i (traceTake h i hi)).switched = false := by
  cases i with
  | zero => exact hin
  | succ j =>
    rw [trace_take_snoc h hi]
    simp only [poolHistoryState, Fin.init_snoc, Fin.snoc_last, PoolCounts.advance]
    exact hbefore j (Nat.lt_succ_self j)

end WindowCompare
