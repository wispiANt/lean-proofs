module

public import Joined.NodeRankContinuity

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_pool_uniform {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (F : Row n) (K g : ℕ) (z : ℤ) (f : Row n → ℝ)
    (hi : ((K:ℤ)+z).toNat ≤ m) (ho : ((g:ℤ)-z).toNat ≤ N) :
    (𝔼 π : OrderPair m N, f (chainBlock (π.1.toEmbedding.trans σ)
      (π.2.toEmbedding.trans τ) 0 0 K g z ∪ F)) =
    𝔼 X ∈ slice m ((K:ℤ)+z).toNat, 𝔼 Y ∈ slice N ((g:ℤ)-z).toNat,
      f ((X.map σ ∪ Y.map τ) ∪ F) := by
  let x := ((K:ℤ)+z).toNat
  let y := ((g:ℤ)-z).toNat
  let H (X : Row m) (Y : Row N) := f ((X.map σ ∪ Y.map τ) ∪ F)
  rw [← univ_product_univ,expect_product]
  calc
    _ = 𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
        H (orderPrefix π.toEmbedding x) (orderPrefix ρ.toEmbedding y) := by
      simp only [chainBlock_zero,chainPool,H,x,y,orderPrefix,map_map]
    _ = 𝔼 π : Equiv.Perm (Fin m), 𝔼 Y ∈ slice N y, H (orderPrefix π.toEmbedding x) Y :=
      expect_congr rfl fun π _ => ordered_prefix_expect_slice ho (H (orderPrefix π.toEmbedding x))
    _ = _ := ordered_prefix_expect_slice hi (fun X => 𝔼 Y ∈ slice N y, H X Y)

end Window.Pairs
