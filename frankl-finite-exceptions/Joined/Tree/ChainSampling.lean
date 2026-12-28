module

public import Joined.MergerPoolSampling
public import Joined.Tree.EmbeddedBadPool
public import Joined.Tree.OrderChains

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

private theorem orderPrefix_permute {m n : ℕ} (σ : Fin m ↪ Fin n)
    (π : Equiv.Perm (Fin m)) (k : ℕ) :
    orderPrefix (π.toEmbedding.trans σ) k =
      (π • orderPrefix (Function.Embedding.refl (Fin m)) k).map σ := by
  simp only [orderPrefix, map_refl]
  rw [← map_map]
  congr 1
  rw [map_eq_image]
  rfl

/-- At a fixed offset, the two marginal orders give the uniform
product-slice law of the pool. -/
theorem uniform_ordered_pool {m N n a b : ℕ} (ha : a ≤ m) (hb : b ≤ N)
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (f : Row n → ℝ) :
    (𝔼 π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N),
      f (orderPrefix (π.1.toEmbedding.trans σ) a ∪ orderPrefix (π.2.toEmbedding.trans τ) b)) =
      𝔼 U ∈ productSlice m N a b, f (embedParts σ τ U) := by
  let P := orderPrefix (Function.Embedding.refl (Fin m)) a
  let Q := orderPrefix (Function.Embedding.refl (Fin N)) b
  have hP : P ∈ slice m a := mem_powersetCard.mpr ⟨subset_univ _, orderPrefix_card _ ha⟩
  have hQ : Q ∈ slice N b := mem_powersetCard.mpr ⟨subset_univ _, orderPrefix_card _ hb⟩
  simp only [orderPrefix_permute, ← univ_product_univ, expect_product, productSlice, embedParts]
  change (𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
    f ((π • P).map σ ∪ (ρ • Q).map τ)) =
      𝔼 U ∈ slice m a, 𝔼 V ∈ slice N b, f (U.map σ ∪ V.map τ)
  rw [expect_congr rfl (fun π _ => uniform_permuted_row hQ (fun V => f ((π • P).map σ ∪ V.map τ))),
    expect_comm, expect_congr rfl (fun V _ => uniform_permuted_row hP (fun U => f (U.map σ ∪ V.map τ))),
    expect_comm]

/-- Specialization to the pool read at an integer offset of a group. -/
theorem uniform_group_chain_pool {m N n K g : ℕ} {z : ℤ}
    (hI : (K : ℤ) + z ≤ m) (hO : (g : ℤ) - z ≤ N)
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (f : Row n → ℝ) :
    (𝔼 π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N),
      f (chainPool (π.1.toEmbedding.trans σ) (π.2.toEmbedding.trans τ) K g z)) =
      𝔼 U ∈ productSlice m N ((K : ℤ)+z).toNat ((g : ℤ)-z).toNat, f (embedParts σ τ U) :=
  uniform_ordered_pool (by omega) (by omega) σ τ f

end WindowTree
