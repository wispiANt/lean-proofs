module

public import Joined.Last.Levels
public import Joined.PairCutoffLaws

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Average over disjoint central orders and independent private coins. -/
noncomputable def centralPairMean {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L)
    (F : (ChainOrders b × ChainOrders b) → Fin f.count → Fin f.count → ℝ) : ℝ :=
  Last.Lev.realExpect (centralDisjointOrders b) (fun o =>
    ∑ u, ∑ v, f.weight u*f.weight v*F o u v)

noncomputable def centralAggregateMean {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (o : ChainOrders b × ChainOrders b) : ℝ :=
  let A := (chainOfOrders o.1).row 0 ∪ (chainOfOrders o.2).row 0
  ∑ z ∈ Ioc (-((M+M : ℕ) : ℤ)) (max 0 (L+L)),
    Window.expectation (aggregateExtensions b A z) (aggregateTerm f z)

noncomputable def centralAggregateVariance {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (o : ChainOrders b × ChainOrders b) : ℝ :=
  let A := (chainOfOrders o.1).row 0 ∪ (chainOfOrders o.2).row 0
  ∑ z ∈ Ioc (-((M+M : ℕ) : ℤ)) (max 0 (L+L)),
    let m := Window.expectation (aggregateExtensions b A z) (aggregateTerm f z)
    Window.expectation (aggregateExtensions b A z) (fun Y => (aggregateTerm f z Y-m)^2)

end WindowRanks
