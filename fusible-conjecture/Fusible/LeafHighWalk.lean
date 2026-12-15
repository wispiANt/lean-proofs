-- `LeafHighWalk`: the leaf HighWalk of `ComparisonEnds`.
module

public import Fusible.ComparisonEnds
public import Fusible.LMiddle

@[expose] public section

/-!
`HighWalk` (ComparisonEnds) asks for the pay case h(F) ≤ h(r) or the numbers
K, d', s, λ together with the index-gain inequality h(y') + d'(λ+2) ≤ h(x') + s.

This module proves `HighWalk` from `HighStop`, which keeps only the walk construction:
* the pay case as the visit that payment (9) needs (`L_middle.Paid`), closed here by
  `StoppedSync.replacement` against strict failure;
* otherwise the stop z of the y' walk as Lean objects: the y' trace of s steps to (z, m),
  the x' trace to (z, m+d'), the counted itinerary from (z, m) with λ limit departures, and
  the counts K ≥ 5, e' ≥ 4, j ≤ K+d'+1, 2s ≤ (K−5)(K−2), (K−2)(K−3) ≤ 2λ.
The height inequality is proved here: exact pure-cell prices along both traces
(`CellTrace.price_below`) and the index gain (8) (`StoppedSync.cell_height_gain`). -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_highwalk
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open Integration (Comparison High)
open L_comparisonends (HighWalk high_proved cell_fus trace_le)
open L_middle (Paid fusible_of_hmax_pos)
noncomputable section

/-- Walk data required by HighStop.

Pay case: the r walk makes the visit that (9) needs; r is
fusible there (r is infinite).

Otherwise: the y' walk stops at its first base z ≤ a' after s steps at index m
and precision K; x' reaches z with index lead d ≥ 1; λ = l counts the limit departures of the
itinerary from (z, m) (marked limits 7/4 − b_i − b_j, 3 ≤ i < j ≤ K). Here
y' = 𝒞(b,k) − b_{e'}, x' = 𝒞(a,i) − b_j, e' = N−q, j = N−p. -/
def HighStop : Prop := ∀ {P F r a b : ℚ} {N p q i k : ℕ},
  Comparison P F r a b N p q i k → a < b → 7/4 ≤ a →
    (IsFusible r ∧ Paid r a N p) ∨
    ∃ (z : ℚ) (K d s l m t D J : ℕ), IsFusible z ∧ 1 ≤ z ∧
      5 ≤ K ∧ 1 ≤ d ∧ 4 ≤ N - q ∧ N - p ≤ K + d + 1 ∧
      2*s ≤ (K-5)*(K-2) ∧ (K-2)*(K-3) ≤ 2*l ∧
      CellTrace 1 (cellR b k - bit (N-q)) s (cellR z m) ∧
      CellTrace 1 (cellR a i - bit (N-p)) t (cellR z (m+d)) ∧
      CellItinerary 2 z m D J l

/-- The shifted endpoint 𝒞(a,i) − b_(N−p) of a strict lag is occupied and below P
("Both are pure"). -/
theorem shifted_cell {P x a : ℚ} {p N i : ℕ} (u : StrictLag x p a i) (g : LeastGrid x N)
    (xP : x < P) (pN : p < N) :
    IsFusible (cellR a i - bit (N-p)) ∧ cellR a i - bit (N-p) < P := by
  obtain ⟨_, gc⟩ := lag_grid u g
  obtain ⟨fa, a1, w⟩ := u
  obtain ⟨a0, i0, _, _, fa0, a01, eq, _, _⟩ := Integration.tick_lead fa a1 gc (by omega)
  refine ⟨by rw [eq]; exact cell_fus fa0 a01 i0, ?_⟩
  have le := trace_le w.to_trace le_rfl
  have := bit_pos (N-p)
  linarith

/-- Exact prices along both traces plus the index gain (8) at the stop. -/
theorem stop_gain {P x' y' z : ℚ} {d s l m t D J : ℕ} (ih : IH P)
    (fx : IsFusible x') (xP : x' < P) (fy : IsFusible y') (yP : y' < P)
    (fz : IsFusible z) (z1 : 1 ≤ z)
    (wy : CellTrace 1 y' s (cellR z m)) (wx : CellTrace 1 x' t (cellR z (m+d)))
    (it : CellItinerary 2 z m D J l) :
    hmax y' + d*(l+2) ≤ hmax x' + s := by
  obtain ⟨_, zmP, hy⟩ := CellTrace.price_below ih fy yP wy
  obtain ⟨fzd, zdP, hx⟩ := CellTrace.price_below ih fx xP wx
  have g := StoppedSync.cell_height_gain ih it d (cell_fus fz z1 m) zmP fzd zdP
  omega

/-- The leaf HighWalk, exactly as stated in ComparisonEnds, under HighStop. -/
theorem highWalk_proved (stop : HighStop) : HighWalk := by
  intro P F r a b N p q i k c ab ha
  have pq := c.time
  have qN := c.positive
  rcases stop c ab ha with ⟨fr, y, s, k', B, fy, visit, atVisit, enough, time⟩ |
      ⟨z, K, d, s, l, m, t, D, J, fz, z1, K5, d1, e4, jK, hs, hl, wy, wx, it⟩
  · left
    have ff : IsFusible F := fusible_of_hmax_pos (by have := c.fail; omega)
    exact (StoppedSync.replacement c.ih ff c.fp c.f2 c.gf fr c.rp c.lf.1 c.lf.2.1 fy
      c.lf.2.2 visit atVisit enough time).1
  · right
    obtain ⟨fx, xP⟩ := shifted_cell c.lf c.gf c.fp (by omega)
    obtain ⟨fy, yP⟩ := shifted_cell c.lr c.gr c.rp qN
    exact ⟨K, d, s, l, K5, d1, e4, jK, hs, hl, stop_gain c.ih fx xP fy yP fz z1 wy wx it⟩

/-- The consumer: the High slot of `Integration` under HighStop. -/
theorem high_of_stop (stop : HighStop) : High := high_proved (highWalk_proved stop)

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_highwalk

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_highwalk.shifted_cell
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_highwalk.stop_gain
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_highwalk.highWalk_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_highwalk.high_of_stop
