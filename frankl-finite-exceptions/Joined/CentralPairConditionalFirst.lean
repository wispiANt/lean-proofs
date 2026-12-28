module

public import Joined.CentralPairConditionalMean
public import Joined.FrozenSplitProductLaw

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Reveal the first central row, then sample the second from its
complement and complete both orders independently. -/
theorem central_pair_conditioned_first {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) (hI : b.K+b.K ≤ b.m) (hO : b.g+b.g ≤ b.N)
    (F : ChainOrders b → ChainOrders b → ℝ) :
    (𝔼 o ∈ centralDisjointOrders b, F o.1 o.2) =
      𝔼 U ∈ slice b.m b.K, 𝔼 V ∈ slice b.N b.g,
        𝔼 X ∈ Uᶜ.powersetCard b.K, 𝔼 Y ∈ Vᶜ.powersetCard b.g,
          𝔼 p ∈ centralOrderFiber b U V, 𝔼 q ∈ centralOrderFiber b X Y, F p q := by
  rw [central_pair_conditional_mean hm hI hO F]
  exact (disjoint_product_union_disintegration (fun U V X Y =>
    𝔼 p ∈ centralOrderFiber b U V, 𝔼 q ∈ centralOrderFiber b X Y, F p q)).symm

end WindowRanks
