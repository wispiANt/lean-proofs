module

public import DomaticStars

@[expose] public section

/-! # Final statements. See `Challenge.lean` for the same statements with their definitions. -/

namespace DomaticStars

universe u

-- Mirror the declaration context in Challenge for identical universe names.
variable {V : Type*}

/-- **Theorem 1.** Let `r, k ≥ 1` and let `G` be a finite graph with no induced `S(r,r)` and minimum
degree at least `4k · max(r, 15 + 6 ln k + 2 ln r)`. Then `G` has `k` pairwise disjoint total
dominating sets. -/
theorem theorem_one {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r k : ℕ}
    (hr : 1 ≤ r) (hk : 1 ≤ k) (hfree : InducedFree (doubleStar r) G)
    (hδ : 4 * (k : ℝ) * max (r : ℝ) (15 + 6 * Real.log k + 2 * Real.log r) ≤ G.minDegree) :
    HasDisjointTotalDominating G k :=
  exists_disjoint_total_dominating G hr hk hfree hδ

/-- **Corollary 2.** For `r ≥ 1`, every finite `G` with no induced `S(r,r)` and minimum degree `δ ≥ 1` has
domatic number at least `⌊δ / (32 ln δ + 4r + 60)⌋`. -/
theorem corollary_two {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hr : 1 ≤ r) (hfree : InducedFree (doubleStar r) G) (hδ : 1 ≤ G.minDegree) :
    ⌊(G.minDegree : ℝ) / (32 * Real.log G.minDegree + 4 * r + 60)⌋₊ ≤ domaticNumber G :=
  floor_le_domaticNumber G hr hfree hδ

/-- For every `r ≥ 1`, the domatic number of graphs with no induced `S(r,r)` tends to infinity with the
minimum degree. -/
theorem domaticNumber_tendsto (r m : ℕ) (hr : 1 ≤ r) :
    ∃ d₀ : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      InducedFree (doubleStar r) G → d₀ ≤ G.minDegree → m ≤ domaticNumber G :=
  exists_minDegree_bound r m hr

/-- **Conjecture 3, sufficiency half.** For every finite tree `H` of diameter at most 3, the class of
graphs with no induced copy of `H` is DOM-bounded. -/
theorem conjecture_three_sufficiency {W : Type*} [Fintype W] (H : SimpleGraph W) (hH : H.IsTree)
    (hdiam : H.diam ≤ 3) : DOMBounded.{u} fun _ G => InducedFree H G :=
  domBounded_of_tree H hH hdiam

end DomaticStars
