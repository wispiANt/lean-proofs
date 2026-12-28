module

public import Joined.PoolTrace
public import Joined.TraceUniform

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

noncomputable def poolHistoryState (initial : PoolCounts) (R : ℝ) :
    ∀ i, (Fin i → PoolStepOutcome) → PoolCounts
  | 0, _ => initial
  | i+1, h => (poolHistoryState initial R i (Fin.init h)).advance R (h (Fin.last i))

theorem pool_history_count (initial : PoolCounts) (R : ℝ) (i : ℕ) (h : Fin i → PoolStepOutcome) :
    (poolHistoryState initial R i h).pool = initial.pool - membershipCount (poolMembership ∘ h) := by
  induction i with
  | zero => simp [poolHistoryState, membershipCount]
  | succ i ih =>
    have he : Fin.snoc (Fin.init h) (h (Fin.last i)) = h := Fin.snoc_init_self h
    rw [← he]
    have hp : poolMembership ∘ Fin.snoc (Fin.init h) (h (Fin.last i)) =
        Fin.snoc (poolMembership ∘ Fin.init h) (poolMembership (h (Fin.last i))) := by
      ext j
      refine Fin.lastCases ?_ (fun a => ?_) j <;> simp [Fin.init]
    simp only [poolHistoryState, Fin.init_snoc, Fin.snoc_last, PoolCounts.advance, ih,
      hp, membershipCount_snoc, Nat.sub_sub]
    congr 2
    simp [poolMembership]

/-- The complete pool marginal is uniform over fixed-size membership
patterns. The pool quota is updated independently of the row policy. -/
theorem pool_trace_uniform_pool (M : ℕ) (initial : PoolCounts) (hL : initial.pool ≤ M)
    (R : ℝ) (p : ∀ i, (Fin i → Bool) → ℝ) (hp : ∀ i h, 0 ≤ p i h ∧ p i h ≤ 1)
    (v : ∀ i, (Fin i → PoolStepOutcome) → ℝ) (g : Fin M → Bool) :
    let K (i : ℕ) (h : Fin i → PoolStepOutcome) :=
      poolStepMass (p i (Prod.fst ∘ h)) (v i h)
        (((poolHistoryState initial R i h).pool : ℝ) / (M-i : ℕ))
    (∑ h : Fin M → PoolStepOutcome, if poolMembership ∘ h = g then finiteTraceMass K M h else 0) =
      if membershipCount g = initial.pool then ((M.choose initial.pool : ℝ)⁻¹) else 0 := by
  simp only [pool_history_count]
  exact ((pool_trace_marginals p
    (fun i h => (((initial.pool-membershipCount h : ℕ) : ℝ) / (M-i : ℕ))) v hp M g).2.trans
      (uniform_trace_full M initial.pool hL g))

end WindowCompare
