module

public import Joined.PoolBudget

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

theorem pool_process_trace_entropy {M : ℕ} (initial : PoolCounts) (R : ℝ) (hR : 1 < R)
    (p : (Fin M → Bool) → ℝ) (hp : Window.IsFiniteLaw univ p)
    (hRank : ∀ x, p x ≠ 0 → membershipCount x = initial.original) (hinit : initial.Valid M) :
    relativeEntropy univ (finiteTraceMass (poolProcess initial R p) M)
      (finiteTraceMass (poolReference initial R p) M) ≤
    5 * relativeEntropy univ p
      (fun x => if membershipCount x = initial.original then ((M.choose initial.original : ℝ)⁻¹) else 0) := by
  let P := poolProcess initial R p
  let Q := poolReference initial R p
  let P' (i : ℕ) (g : Fin i → Bool) := bitTransition (poolInputProb p i g)
  let Q' := poolUniformInput M initial.original
  have hn (x) := hp.1 x (mem_univ x)
  have hpl (i : ℕ) (h : Fin i → PoolStepOutcome) : Window.IsFiniteLaw univ (P i h) :=
    pool_process_law initial R p i h
  have hql (i : ℕ) (h : Fin i → PoolStepOutcome) : Window.IsFiniteLaw univ (Q i h) :=
    pool_reference_is_law initial R p i h
  have hpl' (i : ℕ) (h : Fin i → Bool) : Window.IsFiniteLaw univ (P' i h) :=
    bit_law (pool_input_bounds p hn i h).1 (pool_input_bounds p hn i h).2
  have hql' (i : ℕ) (h : Fin i → Bool) : Window.IsFiniteLaw univ (Q' i h) :=
    bit_law (pool_rate_bounds _ _).1 (pool_rate_bounds _ _).2
  have hmass (i : ℕ) (h : Fin i → Bool) :
      finiteTraceMass P' i h = prefixLawMass p i h :=
    trace_from_conditionals (prefixLawMass p) (fun _ _ => 0) (prefix_law_nonnegative p hn)
      (prefix_law_zero p hp.2) (prefix_law_split p) i h
  have hstep (i : ℕ) (hi : i < M) (h : Fin i → PoolStepOutcome)
      (hh : 0 < finiteTraceMass P i h) :=
    pool_budget_step hR hi (pool_process_valid initial R p hp hRank hinit i hi.le h hh)
      hn hRank (pool_process_positive_prefix initial R p hp h hh)
  have hsupport : ∀ i ≤ M, ∀ h, 0 < finiteTraceMass P i h → 0 < finiteTraceMass Q i h := by
    intro i
    induction i with
    | zero => exact fun _ _ _ => zero_lt_one
    | succ i ih =>
      intro hi h hh
      rw [← Fin.snoc_init_self h, finiteTraceMass_snoc] at hh ⊢
      obtain ⟨ha,hb⟩ := (mul_pos_iff.mp hh).resolve_right
        (fun hc => (not_lt_of_ge (finite_trace_nonnegative P hpl i _)) hc.1)
      exact mul_pos (ih (by omega) _ ha) ((hstep i (by omega) _ ha).1 _ hb)
  have hsupport' (i : ℕ) (hi : i ≤ M) (h : Fin i → Bool)
      (hh : 0 < finiteTraceMass P' i h) : 0 < finiteTraceMass Q' i h :=
    pool_original_uniform_support hinit.1 hi p hRank h (hmass i h ▸ hh)
  have hstep' (i : ℕ) (hi : i < M) (h : Fin i → Bool) (o : Bool)
      (hh : 0 < finiteTraceMass P' i h) (ho : 0 < P' i h o) : 0 < Q' i h o := by
    have ht : 0 < finiteTraceMass P' (i+1) (Fin.snoc h o) := by
      rw [finiteTraceMass_snoc]
      exact mul_pos hh ho
    have ht' := hsupport' (i+1) hi (Fin.snoc h o) ht
    rw [finiteTraceMass_snoc] at ht'
    exact ((mul_pos_iff.mp ht').resolve_right
      (fun hc => (not_lt_of_ge (finite_trace_nonnegative Q' hql' i _)) hc.1)).2
  have hproj (i : ℕ) (h : Fin i → PoolStepOutcome) (y : Bool) :
      (∑ x, if x.1 = y then P i h x else 0) = P' i (Prod.fst ∘ h) y :=
    pool_step_prescribed_projection _ _ _ (pool_input_bounds p hn i _).1
      (pool_input_bounds p hn i _).2 y
  have h := trace_entropy_comparison Prod.fst P Q P' Q' hproj 5 M
    (fun i hi h hh => (hstep i hi h hh).2) (finite_trace_nonnegative P hpl)
    (fun i hi => trace_entropy_succ i P Q (hpl i) (hql i)
      (finite_trace_nonnegative P hpl i) (finite_trace_nonnegative Q hql i) (hsupport i hi.le)
      (fun h x hh => (hstep i hi h hh).1 x))
    (fun i hi => trace_entropy_succ i P' Q' (hpl' i) (hql' i)
      (finite_trace_nonnegative P' hpl' i) (finite_trace_nonnegative Q' hql' i) (hsupport' i hi.le)
      (fun h x => hstep' i hi h x))
  have he₁ : finiteTraceMass P' M = p :=
    funext fun h => (hmass M h).trans (prefix_law_full p h)
  have he₂ : finiteTraceMass Q' M = fun h =>
      if membershipCount h = initial.original then ((M.choose initial.original : ℝ)⁻¹) else 0 :=
    funext fun h => (pool_uniform_clipped M initial.original hinit.1 M le_rfl h).trans
      (uniform_trace_full M initial.original hinit.1 h)
  rw [he₁, he₂] at h
  exact h

end WindowCompare
