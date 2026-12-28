module

public import Joined.TraceEntropyComparison

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

def traceReward {Ω : Type*} (cost : ∀ i, (Fin i → Ω) → Ω → ℝ) :
    ∀ i, (Fin i → Ω) → ℝ
  | 0, _ => 0
  | i+1, h => traceReward cost i (Fin.init h) + cost i (Fin.init h) (h (Fin.last i))

theorem trace_reward_expectation {Ω : Type*} [Fintype Ω] (P : ∀ i, (Fin i → Ω) → Ω → ℝ)
    (hP : ∀ i h, Window.IsFiniteLaw (univ : Finset Ω) (P i h))
    (cost : ∀ i, (Fin i → Ω) → Ω → ℝ) (i : ℕ) :
    (∑ h, finiteTraceMass P i h * traceReward cost i h) =
      ∑ j ∈ range i, ∑ h, finiteTraceMass P j h * (∑ o, P j h o * cost j h o) := by
  induction i with
  | zero => simp [traceReward]
  | succ i ih =>
    let e := (Equiv.prodComm (Fin i → Ω) Ω).trans (Fin.snocEquiv (fun _ : Fin (i+1) => Ω))
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, sum_range_succ, ← ih, ← sum_add_distrib]
    apply sum_congr rfl
    intro h _
    have he (o : Ω) : finiteTraceMass P (i+1) (e (h,o)) * traceReward cost (i+1) (e (h,o)) =
        finiteTraceMass P i h * (traceReward cost i h * P i h o + P i h o * cost i h o) := by
      simp [e, Fin.snocEquiv, finiteTraceMass_snoc, traceReward]
      ring
    rw [sum_congr rfl (fun o _ => he o), ← mul_sum, sum_add_distrib, ← mul_sum, (hP i h).2,
      mul_one, mul_add]

theorem trace_entropy_telescopes {Ω : Type*} [Fintype Ω] (P Q : ∀ i, (Fin i → Ω) → Ω → ℝ)
    (n : ℕ) (hs : ∀ i < n,
      relativeEntropy univ (finiteTraceMass P (i+1)) (finiteTraceMass Q (i+1)) =
      relativeEntropy univ (finiteTraceMass P i) (finiteTraceMass Q i) +
        ∑ h, finiteTraceMass P i h * relativeEntropy univ (P i h) (Q i h)) :
    (∑ j ∈ range n, ∑ h, finiteTraceMass P j h * relativeEntropy univ (P j h) (Q j h)) =
      relativeEntropy univ (finiteTraceMass P n) (finiteTraceMass Q n) := by
  induction n with
  | zero => simp [finiteTraceMass, relativeEntropy]
  | succ n ih =>
    rw [sum_range_succ, ih (fun i hi => hs i (hi.trans (Nat.lt_succ_self n))), hs n (Nat.lt_succ_self n)]

end WindowCompare
