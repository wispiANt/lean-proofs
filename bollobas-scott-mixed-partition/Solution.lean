module

public import BollobasScott

public section

/-! The mixed-size disproof, explicit counterexamples, obstructions, thresholds and positive
results for finite simple hypergraphs. -/

namespace BollobasScott

/-- The mixed-size bipartition bound in Bollobás–Scott (2002), display (19), is false. -/
theorem not_bollobas_scott : ¬ Conjecture :=
  fun h => not_asymptotic_six (h 6 (by decide))

/-- Every cut misses the proposed bound by more than m/10000 on one side.
The simple hypergraph has both 3-edges and 6-edges. -/
theorem arbitrarily_large_counterexamples (M : ℕ) :
    ∃ (V : Type) (_fin : Fintype V) (_eq : DecidableEq V) (H : Hypergraph V),
      M ≤ H.card ∧ (∀ e ∈ H, e.card = 3 ∨ e.card = 6) ∧
      0 < edgeCount H 3 ∧ 0 < edgeCount H 6 ∧
      ∀ A : Finset V, min (meeting H A : ℝ) (meeting H Aᶜ : ℝ) <
        7 * (edgeCount H 3 : ℝ) / 8 + 63 * (edgeCount H 6 : ℝ) / 64 -
          (H.card : ℝ) / 10000 :=
  explicit_gap M

/-- Every interval containing the two obstruction sizes fails for each fixed k ≥ 2. -/
theorem negative {k s r : ℕ} (hk : 2 ≤ k) (_hs : 1 ≤ s) (_hsr : s ≤ r)
    (hr : 2 * max s 3 ≤ r) : ¬ Good k s r :=
  interval_failure hk hr

/-- For simple hypergraphs the bound holds through rank three without degree assumptions. -/
theorem positive {k s r : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) (_hsr : s ≤ r)
    (hr : r ≤ 3) : Good k s r :=
  positive_interval hk hs hr

/-- Sharp threshold under vanishing relative pair codegree. -/
theorem Companion.sharp_threshold {k s r : ℕ} (hk : 2 ≤ k) (hs : 3 ≤ s) (hsr : s ≤ r) :
    Companion.Good k s r ↔ r < 2*s :=
  Companion.pair_boundary hk hs hsr

/-- Sharp threshold under the short-extension hypothesis. -/
theorem core_threshold {k s r h : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) (hsr : s ≤ r)
    (hh : 2 ≤ h) (ha : s ≤ h+1) : CoreGood k s r h ↔ r < 2*(h+1) :=
  core_boundary hk hs hsr hh ha

/-- Sharp threshold under the vertex-density hypothesis. -/
theorem dense_threshold {k s r a : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) (hsr : s ≤ r)
    (ha : 1 ≤ a) (hsa : s ≤ a+2) : DenseGood k s r a ↔ r < 2*(a+2) :=
  density_boundary hk hs hsr ha hsa

/-- Two colors and rank at most four. Only vertices other than v need a degree bound. -/
theorem Hub.one_heavy_four {V : Type} [DecidableEq V] [Fintype V] (H : Hypergraph V) (v : V)
    (hr : ∀ e ∈ H, 1 ≤ e.card ∧ e.card ≤ 4)
    {D E : ℝ} (hd : 0 ≤ D) (hdeg : ∀ w, w ≠ v → (Reserve.degree H w : ℝ) ≤ D)
    (he : 0 ≤ E) (hs : 16*H.card*(D+1) ≤ E^2) : Feasible 2 H (E+1) :=
  Hub.one_exception H v hr hd hdeg he hs

theorem positive_four : Good 2 1 4 := RankFour.rank_four

theorem published_four : AsymptoticBound 4 := RankFour.rank_four_published

end BollobasScott
