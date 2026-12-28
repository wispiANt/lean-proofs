module

public import Joined.TraceEntropy

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

theorem trace_fiber_weighted {Ω Λ : Type*} [Fintype Ω] [Fintype Λ] [DecidableEq Λ]
    (q : Ω → Λ) (K : ∀ n, (Fin n → Ω) → Ω → ℝ) (L : ∀ n, (Fin n → Λ) → Λ → ℝ)
    (hK : ∀ n h y, (∑ x : Ω, if q x = y then K n h x else 0) = L n (q ∘ h) y)
    (n : ℕ) (f : (Fin n → Λ) → ℝ) :
    (∑ h, finiteTraceMass K n h * f (q ∘ h)) = ∑ y, finiteTraceMass L n y * f y := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun h => q ∘ h) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro y _
  calc
    _ = ∑ h ∈ univ.filter (fun h => q ∘ h = y), finiteTraceMass K n h * f y :=
      sum_congr rfl fun h hh => by rw [(mem_filter.mp hh).2]
    _ = _ := by
      rw [← sum_mul, sum_filter, trace_projection q K L hK]

/-- A one-step relative entropy comparison with a projected process adds
along the trace. This packages the chain rule and the prefix projection
needed to sum the local prescribed-pool charges. -/
theorem trace_entropy_comparison {Ω Λ : Type*} [Fintype Ω] [Fintype Λ] [DecidableEq Λ]
    (q : Ω → Λ) (P Q : ∀ n, (Fin n → Ω) → Ω → ℝ)
    (P' Q' : ∀ n, (Fin n → Λ) → Λ → ℝ)
    (hproj : ∀ i h y, (∑ x : Ω, if q x = y then P i h x else 0) = P' i (q ∘ h) y)
    (c : ℝ) (n : ℕ)
    (hstep : ∀ i < n, ∀ h, 0 < finiteTraceMass P i h → relativeEntropy univ (P i h) (Q i h) ≤
      c * relativeEntropy univ (P' i (q ∘ h)) (Q' i (q ∘ h)))
    (hn : ∀ i h, 0 ≤ finiteTraceMass P i h)
    (chain : ∀ i < n, relativeEntropy univ (finiteTraceMass P (i+1)) (finiteTraceMass Q (i+1)) =
      relativeEntropy univ (finiteTraceMass P i) (finiteTraceMass Q i) +
        ∑ h, finiteTraceMass P i h * relativeEntropy univ (P i h) (Q i h))
    (chain' : ∀ i < n, relativeEntropy univ (finiteTraceMass P' (i+1)) (finiteTraceMass Q' (i+1)) =
      relativeEntropy univ (finiteTraceMass P' i) (finiteTraceMass Q' i) +
        ∑ h, finiteTraceMass P' i h * relativeEntropy univ (P' i h) (Q' i h))
    :
    relativeEntropy univ (finiteTraceMass P n) (finiteTraceMass Q n) ≤
      c * relativeEntropy univ (finiteTraceMass P' n) (finiteTraceMass Q' n) := by
  induction n with
  | zero => simp [relativeEntropy, finiteTraceMass]
  | succ n ih =>
    rw [chain n (Nat.lt_succ_self n), chain' n (Nat.lt_succ_self n), mul_add]
    apply add_le_add (ih (fun i hi => hstep i (hi.trans (Nat.lt_succ_self n)))
      (fun i hi => chain i (hi.trans (Nat.lt_succ_self n)))
      (fun i hi => chain' i (hi.trans (Nat.lt_succ_self n))))
    calc
      _ ≤ ∑ h : Fin n → Ω, finiteTraceMass P n h *
            (c * relativeEntropy univ (P' n (q ∘ h)) (Q' n (q ∘ h))) :=
        sum_le_sum fun h _ => by
          rcases (hn n h).eq_or_lt with he | hp
          · simp [← he]
          · exact mul_le_mul_of_nonneg_left (hstep n (Nat.lt_succ_self n) h hp) hp.le
      _ = _ := by
        simp only [mul_left_comm _ c, ← mul_sum]
        rw [trace_fiber_weighted q P P' hproj n (fun h => relativeEntropy univ (P' n h) (Q' n h))]

end WindowCompare
