module

public import Joined.PoolLevelMass

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

theorem entropy_data_processing_univ {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (p q : α → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hs : ∀ i, 0 < p i → 0 < q i) :
    relativeEntropy univ (fun y => ∑ i, if f i = y then p i else 0)
      (fun y => ∑ i, if f i = y then q i else 0) ≤ relativeEntropy univ p q := by
  have h := entropy_data_processing univ f p q (fun i _ => hp i) (fun i _ => hq i) (fun i _ => hs i)
  simp only [sum_filter] at h
  refine le_trans (le_of_eq ?_) h
  apply (sum_subset (subset_univ _) ?_).symm
  intro y _ hy
  have hz : ∀ i, f i ≠ y := fun i he => hy (mem_image.mpr ⟨i, mem_univ _, he⟩)
  simp [hz]

theorem pool_process_reference_support {M : ℕ} (initial : PoolCounts) (R : ℝ) (hR : 1 < R)
    (p : (Fin M → Bool) → ℝ) (hp : Window.IsFiniteLaw univ p)
    (hRank : ∀ x, p x ≠ 0 → membershipCount x = initial.original) (hinit : initial.Valid M)
    (i : ℕ) (hi : i ≤ M) (h : Fin i → PoolStepOutcome)
    (hh : 0 < finiteTraceMass (poolProcess initial R p) i h) :
    0 < finiteTraceMass (poolReference initial R p) i h := by
  induction i with
  | zero => exact zero_lt_one
  | succ i ih =>
    rw [← Fin.snoc_init_self h, finiteTraceMass_snoc] at hh ⊢
    obtain ⟨ha,hb⟩ := (mul_pos_iff.mp hh).resolve_right
      (fun hc => (not_lt_of_ge (pool_process_nonnegative initial R p i _)) hc.1)
    have hv := pool_process_valid initial R p hp hRank hinit i (by omega) (Fin.init h) ha
    have hx := pool_process_positive_prefix initial R p hp (Fin.init h) ha
    have hs := pool_budget_step hR (show i < M by omega) hv (fun x => hp.1 x (mem_univ x)) hRank hx
    exact mul_pos (ih (by omega) _ ha) (hs.1 _ hb)

/-- The full pool-and-row output has at most five times the input's entropy
relative to uniform sampling, for any fixed order of the labels. -/
theorem pool_projected_entropy {M : ℕ} (initial : PoolCounts) (R : ℝ) (hR : 1 < R)
    (p : (Fin M → Bool) → ℝ) (hp : Window.IsFiniteLaw univ p)
    (hRank : ∀ x, p x ≠ 0 → membershipCount x = initial.original) (hinit : initial.Valid M) :
    relativeEntropy univ
      (fun h : Fin M → PoolLevel =>
        ∑ x : Fin M → PoolStepOutcome, if Prod.snd ∘ x = h then
          finiteTraceMass (poolProcess initial R p) M x else 0)
      (fun h => if membershipCount (selectedMembership ∘ h) = initial.selected ∧
          membershipCount (levelIsPool ∘ h) = initial.pool then
        ((M.choose initial.pool : ℝ) * initial.pool.choose initial.selected)⁻¹ else 0) ≤
    5 * relativeEntropy univ p
      (fun x => if membershipCount x = initial.original then ((M.choose initial.original : ℝ)⁻¹) else 0) := by
  refine le_trans ?_ (pool_process_trace_entropy initial R hR p hp hRank hinit)
  have h := entropy_data_processing_univ (fun x : Fin M → PoolStepOutcome => Prod.snd ∘ x)
    (finiteTraceMass (poolProcess initial R p) M) (finiteTraceMass (poolReference initial R p) M)
    (pool_process_nonnegative initial R p M)
    (finite_trace_nonnegative _ (pool_reference_is_law initial R p) M)
    (pool_process_reference_support initial R hR p hp hRank hinit M le_rfl)
  have he (g : Fin M → PoolLevel) :=
    (pool_reference_level_projection initial R p M g).trans
      (level_reference_full hinit.2.1 hinit.2.2.1 g)
  simp_rw [he] at h
  exact h

end WindowCompare
