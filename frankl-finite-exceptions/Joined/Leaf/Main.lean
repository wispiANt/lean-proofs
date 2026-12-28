module

public import Joined.Leaf.Deduce
public import Joined.Leaf.Triple
public import Joined.Leaf.VarianceLimit

@[expose] public section

/-! The results of this package. The only open hypothesis is the statement for one pair leaf. -/

open Window WindowLong

namespace WindowMean

/-- **32.7(b)**: the leaf with three rows. -/
theorem tripleLeaf {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {p : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K p) :
    TripleLeaf s K p := triple_leaf h (variance_step h)

/-- Both mean bounds of Theorem X2 from `PairLeaf`. -/
theorem mean_bounds_of_pairLeaf {δ₀ : ℝ}
    (h : ∀ s K p, LongCounterexample δ₀ s K p → PairLeaf s K p) :
    Stmt_mean_full δ₀ ∧ Stmt_mean_marked δ₀ :=
  mean_bounds h fun _ _ _ hs => tripleLeaf hs

/-- (33.2) with the gain for the uniform designs from `PairLeafGain`. -/
theorem gain_inequality_of_pairLeaf {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ}
    {p : (i : ℕ) → PrecisionScore (s.params i).n} (h : LongCounterexample δ₀ s K p)
    (hp : PairLeafGain s K p) : GainInequality s K p fun _ _ => 0 :=
  gain_of_leaves h (uniform_gain h hp (tripleLeaf h))

end WindowMean
