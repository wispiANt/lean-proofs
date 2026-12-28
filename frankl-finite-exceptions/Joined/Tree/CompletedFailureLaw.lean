module

public import Joined.Tree.ActualPoolFailure
public import Joined.Tree.CompletedNodeLaw

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- The failure of the actual signed completed cutoff satisfies both
bad-pool estimates, with no dependence on the cap parameters. -/
theorem completed_order_failure_bounds (J q : ℕ) (hJ : 8 ≤ J) (hq : 1000*J < q) :
    ∃ (C c κ δ₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 0 < c ∧ 0 < κ ∧ 0 < δ₀ ∧
      ∀ {m N n : ℕ} (A : CompletedOrderData m N n) (b : ℕ),
        A.J = J → A.q = q →
        A.L ≤ A.K → k₀ ≤ A.K-A.L → k₀ ≤ A.g+A.L →
        (A.K-A.L)+(A.K-A.L) ≤ m → (A.g+A.L)+(A.g+A.L) ≤ N →
        q ≤ b → b*(A.K-A.L) ≤ m → b*(A.g+A.L) ≤ N →
        Shifted A.family → Disjoint (univ.map A.inside) (univ.map A.outside) →
        StrictMono A.inside → StrictMono A.outside →
        let δ := density (productSlice m N (A.K-A.L) (A.g+A.L))
          (· ∉ acceptedProductSlice A.inside A.outside A.family (A.K-A.L) (A.g+A.L))
        A.failure b ≤ 16*(δ/(b : ℝ)^(J-1))+C*b*δ^(1+c)+18*(b : ℝ)^2*δ^2 ∧
          (δ ≤ δ₀ → A.failure b ≤ δ^(κ*b)) := by
  obtain ⟨C,c,κ,δ₀,k₀,hC,hc,hκ,hδ,hbad⟩ := actual_completed_pool_failure (Ω := Unit) J q hJ hq
  refine ⟨C,c,κ,δ₀,k₀,hC,hc,hκ,hδ,?_⟩
  intro m N n A b hJA hqA hLK hK hg hm hN hqb hIb hOb hD hd hσ hτ δ
  let P := (univ : Finset (OrderPair m N))
  let S := ({()} : Finset Unit)
  let fail (π : OrderPair m N) := ¬A.test b (A.pool b π (A.mid b))
  have h := hbad hLK hK hg hm hN hqb hIb hOb A.inside A.outside A.family hD hd hσ hτ
    S (fun _ => 1) (by simp [S])
  have heq :
      (∑ x ∈ (S ×ˢ P).filter (fun x => fail x.2), (1 : ℝ)/(P.card : ℝ)) = A.failure b := by
    rw [sum_filter,sum_product]
    simp only [S,sum_singleton,CompletedOrderData.failure]
    rw [Fintype.expect_eq_sum_div_card]
    change (∑ π ∈ P, if fail π then 1/(P.card : ℝ) else 0) =
      (∑ π ∈ P, @ite ℝ (fail π) (Classical.propDecidable _) 1 0)/P.card
    rw [sum_div]
    exact sum_congr rfl fun π _ => by split_ifs <;> simp
  have htest : ∀ π : OrderPair m N, fail π ↔
      ¬upperRankRepair A.family (univ.map A.inside) b (A.K+A.g) (A.K+A.L) (J*b/q)
        (chainPool (π.1.toEmbedding.trans A.inside) (π.2.toEmbedding.trans A.outside)
          (b*A.K) (b*A.g) (-(b : ℤ)*A.L)) := by
    intro π
    simp only [fail,CompletedOrderData.test,CompletedOrderData.pool,CompletedOrderData.mid,hJA,hqA]
  have hf : (S ×ˢ P).filter (fun x => fail x.2) =
      (S ×ˢ P).filter (fun x =>
        ¬upperRankRepair A.family (univ.map A.inside) b (A.K+A.g) (A.K+A.L) (J*b/q)
          (chainPool (x.2.1.toEmbedding.trans A.inside) (x.2.2.toEmbedding.trans A.outside)
            (b*A.K) (b*A.g) (-(b : ℤ)*A.L))) := by
    ext x
    simp only [mem_filter,htest]
  rw [hf] at heq
  dsimp only at h
  change (∑ x ∈ _, (1 : ℝ)/(P.card : ℝ)) ≤
    16*(δ/(b : ℝ)^(J-1))+C*b*δ^(1+c)+18*(b : ℝ)^2*δ^2 ∧
      (δ ≤ δ₀ → (∑ x ∈ _, (1 : ℝ)/(P.card : ℝ)) ≤ δ^(κ*b)) at h
  rwa [heq] at h

end WindowTree
