module

public import Joined.Tree.DesignatedCyclicPool
public import Joined.Tree.MarkedRepairBranch

@[expose] public section

open Finset Window LastTools
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- The normalized failure of a designated node, with the free
orders sampled after the weighted marks, is exactly the tilted
fixed-pool event for that node. The occupancy identities retain
the marked slots at their actual cyclic recipients. -/
theorem actual_designated_branch_node_law {m N n : ℕ}
    (A M : Row m) (B T R : Row N) (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (hd : Disjoint (univ.map σ) (univ.map τ))
    (E : CompletedOrderData (m-A.card) (N-B.card) n) (b : ℕ)
    (hM : M ⊆ A) (hT : T ⊆ B) (hR : R ⊆ B)
    (hK : E.L ≤ E.K) (hRsize : R.card ≤ b*E.g)
    (hI : b*(E.K-E.L) ≤ m-A.card) (hO : b*(E.g+E.L)-R.card ≤ N-B.card)
    (w : Fin m → ℝ) (u : Fin N → ℝ) :
    let W (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • M,w x
    let Z (ρ : Equiv.Perm (Fin N)) := ∏ x ∈ ρ • T,u x
    let C := (𝔼 π, W π)*(𝔼 ρ, Z ρ)
    ∃ P : Row m, ∃ Q : Row N, P ∈ slice m (b*(E.K-E.L)) ∧ Q ∈ slice N (b*(E.g+E.L)) ∧
      M∩P = ∅ ∧ T∩Q = T∩R ∧
      (𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
        W π*Z ρ*designatedFailure
          (E.withOrders (realizedFreeEmbedding A π σ) (realizedFreeEmbedding B ρ τ))
          ((ρ • R).map τ) b)/C =
      (𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
        W π*Z ρ*(if ¬ upperRankRepair E.family (univ.map σ) b (E.K+E.g) (E.K+E.L)
          (E.J*b/E.q) (embedParts σ τ (π • P,ρ • Q)) then (1 : ℝ) else 0))/C := by
  intro W Z C
  obtain ⟨P,Q,hP,hQ,hPc,hQc,hMP,hTQ⟩ := designated_fixed_pool_occupancy
    A M B T R hM hT hR hRsize hI hO
  refine ⟨P,Q∪R,hPc,hQc,hMP,hTQ,?_⟩
  have h := actual_designated_tilted_failure A M P B T Q R σ τ hd E b hM hT hR hK hRsize hP hQ w u
  exact congrArg (· / C) h

end WindowTree
