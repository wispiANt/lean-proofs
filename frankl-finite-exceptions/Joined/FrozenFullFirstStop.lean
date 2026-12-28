module

public import Joined.FrozenTrialDiscrepancy

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Full first-row stop on the aggregate, using the same rank clip as
the original row. In the short-cutoff regime these prefixes all fit. -/
noncomputable def aggregateFullFirstStopRank {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (A : Row a.n)
    (x : AggregateOrders (initialSegment a.n b.m) A × Fin f.count) : ℤ :=
  clippedCutoff (-(M : ℤ)) L (fun i => f.test x.2 i (aggregatePrefix b A x.1 i) = true)

/-- The second-row bit, continued by one below its clip and zero above.
Within the clip it reads the remainder of the frozen aggregate. -/
noncomputable def aggregateFullRemainderBit {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (z : ℤ) (A : Row a.n)
    (i : ℤ) (x : AggregateOrders (initialSegment a.n b.m) A × Fin f.count) (v : Fin f.count) : Bool :=
  if z-i ≤ -(M : ℤ) then true
  else if L < z-i then false
  else f.test v (z-i) (aggregateRemainder b A x.1 i (z-i))

/-- Restricting the first-row search to feasible splits leaves the
actual pair bit unchanged, even when the full first stop is outside
that interval. -/
theorem aggregate_full_stop_same_bit {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (z : ℤ) (A : Row a.n)
    (x : AggregateOrders (initialSegment a.n b.m) A × Fin f.count) (v : Fin f.count)
    (hz₁ : -2*(M : ℤ) ≤ z) (hz₂ : z ≤ 2*L)
    (hPass : ∀ i ∈ Icc (-(M : ℤ)) L, (i = -(M : ℤ) ∨ f.test x.2 i
        (aggregatePrefix b A x.1 i) = true) ↔ i ≤ aggregateFullFirstStopRank f A x) :
    aggregateRemainderBit f z A (aggregateFirstStopRank f z A x) x v =
    aggregateFullRemainderBit f z A (aggregateFullFirstStopRank f A x) x v := by
  classical
  let low := -(M : ℤ)
  let lo := max low (z-L)
  let hi := min L (z+M)
  let X := aggregateFullFirstStopRank f A x
  have hLH : low ≤ L := by dsimp [low]; omega
  have hBounds : low ≤ X ∧ X ≤ L := clippedCutoff_bounds low L hLH _
  have hFit : lo ≤ hi := by dsimp [lo,hi,low]; omega
  have hS : aggregateFirstStopRank f z A x = max (lo-1) (min X hi) := by
    apply frozen_cutoff_restriction lo hi X hFit
    intro i hi'
    obtain ⟨hiL,hiU⟩ := mem_Icc.mp hi'
    exact hPass i (mem_Icc.mpr ⟨(le_max_left _ _).trans hiL,hiU.trans (min_le_left _ _)⟩)
  rw [hS]
  change (if lo ≤ max (lo-1) (min X hi) then
      if z-max (lo-1) (min X hi) ≤ low then true else
        f.test v (z-max (lo-1) (min X hi))
          (aggregateRemainder b A x.1 (max (lo-1) (min X hi)) (z-max (lo-1) (min X hi)))
      else false) =
    if z-X ≤ low then true else if L < z-X then false else
      f.test v (z-X) (aggregateRemainder b A x.1 X (z-X))
  by_cases hXL : X < lo
  · have hStop : max (lo-1) (min X hi) = lo-1 := by omega
    have hZ : L < z-X := by dsimp [lo] at hXL; omega
    simp [hStop,show ¬ lo ≤ lo-1 by omega,hZ,show ¬ z-X ≤ low by omega]
  · have hStop : max (lo-1) (min X hi) = min X hi :=
      max_eq_right (by omega)
    rw [hStop]
    by_cases hXH : X ≤ hi
    · rw [min_eq_left hXH,if_pos (by omega : lo ≤ X),if_neg (by dsimp [lo] at hXL; omega :
          ¬ L < z-X)]
    · have hZ : z-hi ≤ low := by dsimp [hi,low] at hXH ⊢; omega
      rw [min_eq_right (by omega : hi ≤ X),if_pos hFit,if_pos hZ,if_pos (by omega : z-X ≤ low)]

end WindowRanks
