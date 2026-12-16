module

public import OrdinaryDiversity.MachineGrowth

@[expose] public section

open Finset
namespace FranklWang.Replay
variable {n : ℕ}

/-- For 16 ≤ n < 200 all of the arithmetic, iteration, stopping tests and
section combinatorics reduce to the common-point lemma, the projected
shadow estimates, and a first-level correlation estimate. -/
theorem middle_of_estimates (hn : 16 ≤ n) (hn' : n < 200)
    (common : ∀ t, n/4 ≤ t → 2*t < n → CommonPoint n t)
    (projection : ∀ F : Family n, uniform F (n/4) → intersecting F → large F (n/4) →
      ∀ t, n/4 ≤ t → 2*t < n → ProjectionData F t)
    (correlation : ∀ F : Family n, uniform F (n/4) → intersecting F → large F (n/4) →
      CorrelationBound F) : middleAssertion n := by
  apply finite_middle hn hn'
  intro F hu hf hl hno
  have large_t (t : ℕ) (hs : n/4 ≤ t) (ht : 2*t < n) : large (up F t) t :=
    large_up hu (by omega) hs (by omega) hl (by omega)
  constructor
  · intro t x hs ht hx hd
    exact deletion_limit (by omega) ht up_uniform (up_intersecting hf)
      (large_t t hs ht) (common t hs ht) (hno t hs ht) (fun i => deletion_tick_le i hx) hd
  · intro t x y hs ht hx
    exact deletion_step (by omega) ht hf (large_t t hs ht) (common t hs ht)
      (hno t hs ht) (projection F hu hf hl t hs ht) hx
  · intro t x w y hs ht hx hd hxw _
    exact whole_step (by omega) ht (projection F hu hf hl t hs ht) hx hd hxw
  · intro t l h h50 hs ht hlp hh _
    exact growth_advance h50 hs ht (large_t _ le_rfl (by omega)) (correlation F hu hf hl) hlp hh

theorem finite_of_estimates {F : Family n} {k : ℕ}
    (hk : 2 ≤ k) (hn : 4*k ≤ n) (hn' : n < 200)
    (hu : uniform F k) (hf : intersecting F)
    (common : ∀ t, n/4 ≤ t → 2*t < n → CommonPoint n t)
    (projection : ∀ F : Family n, uniform F (n/4) → intersecting F → large F (n/4) →
      ∀ t, n/4 ≤ t → 2*t < n → ProjectionData F t)
    (correlation : ∀ F : Family n, uniform F (n/4) → intersecting F → large F (n/4) →
      CorrelationBound F) : conclusion F k :=
  reduce_to_middle hk hn hu hf fun h => middle_of_estimates h hn' common projection correlation

end FranklWang.Replay
