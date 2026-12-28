module

public import Joined.PoolProjection

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

theorem finite_trace_is_law {Ω : Type*} [Fintype Ω] (P : ∀ i, (Fin i → Ω) → Ω → ℝ)
    (hP : ∀ i h, Window.IsFiniteLaw (univ : Finset Ω) (P i h)) (i : ℕ) :
    Window.IsFiniteLaw (univ : Finset (Fin i → Ω)) (finiteTraceMass P i) := by
  refine ⟨fun h _ => finite_trace_nonnegative P hP i h, ?_⟩
  induction i with
  | zero => simp [finiteTraceMass]
  | succ i ih =>
    let e := (Equiv.prodComm (Fin i → Ω) Ω).trans (Fin.snocEquiv (fun _ : Fin (i+1) => Ω))
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, ← ih]
    apply sum_congr rfl
    intro h _
    have he (o : Ω) : finiteTraceMass P (i+1) (e (h,o)) = finiteTraceMass P i h * P i h o := by
      simp [e, Fin.snocEquiv, finiteTraceMass_snoc]
    rw [sum_congr rfl (fun o _ => he o), ← mul_sum, (hP _ h).2, mul_one]

theorem pool_process_pool_law {M : ℕ} (initial : PoolCounts) (R : ℝ)
    (p : (Fin M → Bool) → ℝ) (hL : initial.pool ≤ M) (g : Fin M → Bool) :
    (∑ h : Fin M → PoolStepOutcome, if poolMembership ∘ h = g then
      finiteTraceMass (poolProcess initial R p) M h else 0) =
      if membershipCount g = initial.pool then ((M.choose initial.pool : ℝ)⁻¹) else 0 := by
  rw [trace_projection poolMembership _ (poolUniformInput M initial.pool) ?_ M g]
  · rw [pool_uniform_clipped M initial.pool hL M le_rfl, uniform_trace_full M initial.pool hL]
  · intro i h y
    dsimp only [poolProcess]
    rw [pool_step_membership_projection, pool_history_count]
    rfl

theorem pool_process_output_ranks {M : ℕ} (initial : PoolCounts) (R : ℝ) (hR : 1 < R)
    (p : (Fin M → Bool) → ℝ) (hp : Window.IsFiniteLaw univ p)
    (hRank : ∀ x, p x ≠ 0 → membershipCount x = initial.original) (hinit : initial.Valid M)
    (h : Fin M → PoolStepOutcome) (hh : 0 < finiteTraceMass (poolProcess initial R p) M h) :
    membershipCount (Prod.fst ∘ h) = initial.original ∧
      membershipCount (selectedMembership ∘ Prod.snd ∘ h) = initial.selected ∧
      membershipCount (poolMembership ∘ h) = initial.pool := by
  have hpos := pool_process_positive_prefix initial R p hp h hh
  rw [prefix_law_full] at hpos
  refine ⟨hRank _ hpos.ne', ?_⟩
  let g := Prod.snd ∘ h
  have hQ := pool_process_reference_support initial R hR p hp hRank hinit M le_rfl h hh
  have hproj : 0 < finiteTraceMass (levelReference M initial.selected initial.pool) M g := by
    rw [← pool_reference_level_projection initial R p M g]
    apply hQ.trans_le
    convert single_le_sum
      (f := fun x : Fin M → PoolStepOutcome => if Prod.snd ∘ x = g then
        finiteTraceMass (poolReference initial R p) M x else 0)
      (s := univ) (fun x _ => by split_ifs <;> simp [finite_trace_nonnegative _
        (pool_reference_is_law initial R p)]) (mem_univ h) using 1
    simp [g]
  rw [level_reference_full hinit.2.1 hinit.2.2.1] at hproj
  split_ifs at hproj with hf
  · exact hf
  · exact (lt_irrefl 0 hproj).elim

end WindowCompare
