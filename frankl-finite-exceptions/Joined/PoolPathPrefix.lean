module

public import Joined.PoolMissBudget
public import Joined.PoolOutput
public import Joined.PoolSwitchAggregate

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

def traceTake {Ω : Type*} {n : ℕ} (x : Fin n → Ω) (i : ℕ) (hi : i ≤ n) : Fin i → Ω :=
  fun j => x (Fin.castLE hi j)

theorem trace_take_snoc {Ω : Type*} {n i : ℕ} (x : Fin n → Ω) (hi : i < n) :
    traceTake x (i+1) hi = Fin.snoc (traceTake x i hi.le) (x ⟨i,hi⟩) := by
  ext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [traceTake, Fin.snoc_last]
    rfl
  · simp [traceTake]

theorem finite_trace_take_positive {Ω : Type*} {n : ℕ} (P : ∀ i, (Fin i → Ω) → Ω → ℝ)
    (hP : ∀ i h o, 0 ≤ P i h o) (x : Fin n → Ω) (hx : 0 < finiteTraceMass P n x) :
    ∀ i (hi : i ≤ n), 0 < finiteTraceMass P i (traceTake x i hi) := by
  induction n with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    exact zero_lt_one
  | succ n ih =>
    intro i hi
    by_cases h : i = n+1
    · subst i
      exact hx
    · have hi' : i ≤ n := by omega
      rw [← Fin.snoc_init_self x, finiteTraceMass_snoc] at hx
      have hh := ((mul_pos_iff.mp hx).resolve_right (fun h =>
        (not_lt_of_ge (hP _ _ _)) h.2)).1
      exact ih (Fin.init x) hh i hi'

theorem trace_take_last_count {Ω : Type*} {n i : ℕ} (f : Ω → Bool) (x : Fin n → Ω)
    (hi : i ≤ n) :
    membershipCount (f ∘ x) = membershipCount (f ∘ traceTake x i hi) +
      membershipCount (fun j : Fin (n-i) => f (x ⟨i+j,by omega⟩)) := by
  let e : Fin i ⊕ Fin (n-i) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega))
  unfold membershipCount
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  rfl

theorem trace_reward_take {Ω : Type*} {n : ℕ} (cost : ∀ i, (Fin i → Ω) → Ω → ℝ)
    (x : Fin n → Ω) (i : ℕ) (hi : i ≤ n) :
    traceReward cost i (traceTake x i hi) =
      ∑ j : Fin i, cost j (traceTake x j (j.isLt.le.trans hi)) (x (Fin.castLE hi j)) := by
  induction i with
  | zero => simp [traceReward]
  | succ i ih =>
    rw [trace_take_snoc x hi, traceReward, Fin.init_snoc, Fin.snoc_last, ih (by omega),
      Fin.sum_univ_castSucc]
    rfl

noncomputable def poolTraceState {M : ℕ} (initial : PoolCounts) (R : ℝ) (h : Fin M → PoolStepOutcome)
    (i : Fin (M+1)) : PoolCounts :=
  poolHistoryState initial R i (traceTake h i (Nat.le_of_lt_succ i.isLt))

theorem pool_trace_state_succ {M : ℕ} (initial : PoolCounts) (R : ℝ)
    (h : Fin M → PoolStepOutcome) (i : Fin M) :
    poolTraceState initial R h i.succ = (poolTraceState initial R h i.castSucc).advance R (h i) := by
  dsimp only [poolTraceState, Fin.val_succ, Fin.val_castSucc]
  rw [trace_take_snoc h i.isLt]
  simp [poolHistoryState]


end WindowCompare
