module

public import Joined.PoolInput
public import Joined.PoolTraceSupport

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

noncomputable def poolInputProb {M : ℕ} (p : (Fin M → Bool) → ℝ) :=
  traceConditionalProbability (prefixLawMass p) (fun _ _ => 0)

theorem pool_input_bounds {M : ℕ} (p : (Fin M → Bool) → ℝ) (hp : ∀ x, 0 ≤ p x)
    (i : ℕ) (g : Fin i → Bool) :
    0 ≤ poolInputProb p i g ∧ poolInputProb p i g ≤ 1 :=
  trace_conditional_bounds _ _ (prefix_law_nonnegative p hp)
    (fun _ _ => ⟨le_rfl, zero_le_one⟩) (prefix_law_split p) i g

noncomputable def poolRate (q m : ℕ) : ℝ := ((min q m : ℕ) : ℝ) / m

theorem pool_rate_bounds (q m : ℕ) : 0 ≤ poolRate q m ∧ poolRate q m ≤ 1 := by
  unfold poolRate
  by_cases hm : m = 0
  · simp [hm]
  · exact ⟨by positivity,
      (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hm)).mpr (by exact_mod_cast min_le_right q m)⟩

theorem pool_rate_eq {q m : ℕ} (h : q ≤ m) : poolRate q m = (q : ℝ) / m := by
  simp [poolRate, min_eq_left h]

noncomputable def poolProcess {M : ℕ} (initial : PoolCounts) (R : ℝ) (p : (Fin M → Bool) → ℝ)
    (i : ℕ) (h : Fin i → PoolStepOutcome) : PoolStepOutcome → ℝ :=
  let s := poolHistoryState initial R i h
  let c := poolInputProb p i (Prod.fst ∘ h)
  let u := poolRate s.pool (M-i)
  poolStepMass c (min u (s.selectionThreshold R (M-i) c)) u

theorem pool_process_law {M : ℕ} (initial : PoolCounts) (R : ℝ) (p : (Fin M → Bool) → ℝ)
    (i : ℕ) (h : Fin i → PoolStepOutcome) :
    Window.IsFiniteLaw (univ : Finset PoolStepOutcome) (poolProcess initial R p i h) := by
  have h := pool_rate_bounds (poolHistoryState initial R i h).pool (M-i)
  apply pool_step_law _ (min_le_left _ _) h.2
  apply le_min h.1
  unfold PoolCounts.selectionThreshold
  split
  · positivity
  · exact (coupled_pool_threshold_bounds (by positivity)).1

theorem pool_process_transition {M : ℕ} {initial : PoolCounts} {R : ℝ} {p : (Fin M → Bool) → ℝ}
    {i : ℕ} {h : Fin i → PoolStepOutcome}
    (hv : (poolHistoryState initial R i h).Valid (M-i)) :
    poolProcess initial R p i h =
      (poolHistoryState initial R i h).transition R (M-i) (poolInputProb p i (Prod.fst ∘ h)) := by
  dsimp only [poolProcess, PoolCounts.transition]
  rw [pool_rate_eq hv.2.2.1, min_eq_right (pool_selection_threshold_bounds hv).2]

theorem pool_process_nonnegative {M : ℕ} (initial : PoolCounts) (R : ℝ)
    (p : (Fin M → Bool) → ℝ) (i : ℕ) (h : Fin i → PoolStepOutcome) :
    0 ≤ finiteTraceMass (poolProcess initial R p) i h := by
  induction i with
  | zero => exact zero_le_one
  | succ i ih =>
    rw [← Fin.snoc_init_self h, finiteTraceMass_snoc]
    exact mul_nonneg (ih _) ((pool_process_law initial R p i _).1 _ (mem_univ _))

theorem pool_process_original {M : ℕ} (initial : PoolCounts) (R : ℝ) (p : (Fin M → Bool) → ℝ)
    (hp : Window.IsFiniteLaw univ p) (i : ℕ) (g : Fin i → Bool) :
    (∑ h : Fin i → PoolStepOutcome,
      if Prod.fst ∘ h = g then finiteTraceMass (poolProcess initial R p) i h else 0) =
      prefixLawMass p i g := by
  rw [trace_projection Prod.fst _ (fun i h => bitTransition (poolInputProb p i h)) ?_ i g]
  · exact trace_from_conditionals (prefixLawMass p) (fun _ _ => 0)
      (prefix_law_nonnegative p (fun x => hp.1 x (mem_univ _)))
      (prefix_law_zero p hp.2) (prefix_law_split p) _ _
  · intro i h y
    have hc := pool_input_bounds p (fun x => hp.1 x (mem_univ _)) i (Prod.fst ∘ h)
    exact pool_step_prescribed_projection _ _ _ hc.1 hc.2 y

theorem pool_process_positive_prefix {M : ℕ} (initial : PoolCounts) (R : ℝ)
    (p : (Fin M → Bool) → ℝ) (hp : Window.IsFiniteLaw univ p) {i : ℕ}
    (h : Fin i → PoolStepOutcome) (hh : 0 < finiteTraceMass (poolProcess initial R p) i h) :
    0 < prefixLawMass p i (Prod.fst ∘ h) := by
  rw [← pool_process_original initial R p hp]
  exact hh.trans_le (by
    convert single_le_sum (s := (univ : Finset (Fin i → PoolStepOutcome)))
      (f := fun g => if Prod.fst ∘ g = Prod.fst ∘ h then finiteTraceMass (poolProcess initial R p) i g else 0)
      (fun g _ => by split_ifs <;> simp [pool_process_nonnegative]) (mem_univ h) using 1
    simp)

theorem pool_process_valid {M : ℕ} (initial : PoolCounts) (R : ℝ) (p : (Fin M → Bool) → ℝ)
    (hp : Window.IsFiniteLaw univ p) (hRank : ∀ x, p x ≠ 0 → membershipCount x = initial.original)
    (hinit : initial.Valid M) (i : ℕ) (hi : i ≤ M) (h : Fin i → PoolStepOutcome)
    (hh : 0 < finiteTraceMass (poolProcess initial R p) i h) :
    (poolHistoryState initial R i h).Valid (M-i) := by
  induction i with
  | zero => exact hinit
  | succ i ih =>
    let g := Fin.init h
    let o := h (Fin.last i)
    have he : Fin.snoc g o = h := Fin.snoc_init_self h
    rw [← he, finiteTraceMass_snoc] at hh
    have h₁ := pool_process_nonnegative initial R p i g
    have h₂ := (pool_process_law initial R p i g).1 o (mem_univ _)
    have hg : 0 < finiteTraceMass (poolProcess initial R p) i g := by
      exact lt_of_le_of_ne h₁ fun he => by rw [← he, zero_mul] at hh; exact (lt_irrefl 0 hh)
    have ho : 0 < poolProcess initial R p i g o :=
      lt_of_le_of_ne h₂ fun he => by rw [← he, mul_zero] at hh; exact (lt_irrefl 0 hh)
    have hv := ih (by omega) g hg
    rw [pool_process_transition hv] at ho
    have hn := fun x => hp.1 x (mem_univ x)
    have hc := pool_input_bounds p hn i (Prod.fst ∘ g)
    have hm := pool_process_positive_prefix initial R p hp g hg
    have hend := pool_input_endpoints (show i < M by omega) p hn hRank (fun _ _ => 0) _ hm
    rw [← pool_history_original initial R i g] at hend
    have hs := (pool_trace_advance_valid (show 0 < M-i by omega) hv hc.1 hc.2 hend.1 hend.2 ho).1
    rw [← he]
    simpa only [poolHistoryState, Fin.init_snoc, Fin.snoc_last, show M-(i+1) = M-i-1 by omega]
      using hs

end WindowCompare
