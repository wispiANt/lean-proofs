module

public import Joined.PoolMissStep
public import Joined.TraceReward

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

noncomputable def poolEarlyMiss (initial : PoolCounts) (R : ℝ)
    (i : ℕ) (h : Fin i → PoolStepOutcome) (o : PoolStepOutcome) : ℝ :=
  if (poolHistoryState initial R i h).switch R = false ∧ isPoolMiss o = true then 1 else 0

theorem pool_early_miss_budget {M : ℕ} (initial : PoolCounts) (R : ℝ) (hR : 1 < R)
    (hlog : 4 ≤ Real.log R) (p : (Fin M → Bool) → ℝ) (hp : Window.IsFiniteLaw univ p)
    (hRank : ∀ x, p x ≠ 0 → membershipCount x = initial.original) (hinit : initial.Valid M) :
    (∑ h, finiteTraceMass (poolProcess initial R p) M h * traceReward (poolEarlyMiss initial R) M h) ≤
      (4 / Real.log R) * relativeEntropy univ p
        (fun x => if membershipCount x = initial.original then ((M.choose initial.original : ℝ)⁻¹) else 0) := by
  let P := poolProcess initial R p
  let P' (i : ℕ) (g : Fin i → Bool) := bitTransition (poolInputProb p i g)
  let Q' := poolUniformInput M initial.original
  let c := 4 / Real.log R
  have hn (x) := hp.1 x (mem_univ x)
  have hp' (i : ℕ) (h : Fin i → Bool) : Window.IsFiniteLaw univ (P' i h) :=
    bit_law (pool_input_bounds p hn i h).1 (pool_input_bounds p hn i h).2
  have hq' (i : ℕ) (h : Fin i → Bool) : Window.IsFiniteLaw univ (Q' i h) :=
    bit_law (pool_rate_bounds _ _).1 (pool_rate_bounds _ _).2
  have hm (i : ℕ) (h : Fin i → Bool) :
      finiteTraceMass P' i h = prefixLawMass p i h :=
    trace_from_conditionals (prefixLawMass p) (fun _ _ => 0) (prefix_law_nonnegative p hn)
      (prefix_law_zero p hp.2) (prefix_law_split p) i h
  have hs (i : ℕ) (hi : i ≤ M) (h : Fin i → Bool) :
      0 < finiteTraceMass P' i h → 0 < finiteTraceMass Q' i h := by
    rw [hm]
    exact pool_original_uniform_support hinit.1 hi p hRank h
  have hchain (i : ℕ) (hi : i < M) :=
    trace_entropy_succ i P' Q' (hp' i) (hq' i) (finite_trace_nonnegative P' hp' i)
      (finite_trace_nonnegative Q' hq' i) (hs i hi.le) (fun h o hh ho => by
        have ht := hs (i+1) hi (Fin.snoc h o) (by rw [finiteTraceMass_snoc]; exact mul_pos hh ho)
        rw [finiteTraceMass_snoc] at ht
        exact ((mul_pos_iff.mp ht).resolve_right
          (fun hc => (not_lt_of_ge (finite_trace_nonnegative Q' hq' i _)) hc.1)).2)
  have hproj (i : ℕ) (h : Fin i → PoolStepOutcome) (y : Bool) :
      (∑ x, if x.1 = y then P i h x else 0) = P' i (Prod.fst ∘ h) y :=
    pool_step_prescribed_projection _ _ _ (pool_input_bounds p hn i _).1 (pool_input_bounds p hn i _).2 y
  rw [trace_reward_expectation P (pool_process_law initial R p)]
  calc
    _ ≤ ∑ i ∈ range M, ∑ h, finiteTraceMass P i h *
        (c * relativeEntropy univ (P' i (Prod.fst ∘ h)) (Q' i (Prod.fst ∘ h))) := by
      refine sum_le_sum fun i hi => sum_le_sum fun h _ => ?_
      rcases (pool_process_nonnegative initial R p i h).eq_or_lt with he | hx
      · simp [P, ← he]
      · apply mul_le_mul_of_nonneg_left _ hx.le
        have hi' := mem_range.mp hi
        have hv := pool_process_valid initial R p hp hRank hinit i hi'.le h hx
        have hpos := pool_process_positive_prefix initial R p hp h hx
        have hstep := pool_miss_step hR hlog hi' hv hn hRank hpos
        simp only [poolEarlyMiss, mul_ite, mul_one, mul_zero, P, P', Q', c]
        exact hstep
    _ = c * relativeEntropy univ (finiteTraceMass P' M) (finiteTraceMass Q' M) := by
      simp only [mul_left_comm _ c, ← mul_sum]
      congr 1
      rw [← trace_entropy_telescopes P' Q' M hchain]
      exact sum_congr rfl fun i _ => trace_fiber_weighted Prod.fst P P' hproj i
        (fun h => relativeEntropy univ (P' i h) (Q' i h))
    _ = _ := by
      have he₁ : finiteTraceMass P' M = p :=
        funext fun h => (hm M h).trans (prefix_law_full p h)
      have he₂ : finiteTraceMass Q' M = fun h =>
          if membershipCount h = initial.original then ((M.choose initial.original : ℝ)⁻¹) else 0 :=
        funext fun h => (pool_uniform_clipped M initial.original hinit.1 M le_rfl h).trans
          (uniform_trace_full M initial.original hinit.1 h)
      rw [he₁, he₂]

end WindowCompare
