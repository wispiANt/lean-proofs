module

public import Joined.NodeRootPiece
public import Joined.NodeRootSplit
public import Joined.NodeRootSurge

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_root_certificate {m N n a b t z : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (I F H : Row n) (c : Fin n → ℝ) (K g L M q J : ℕ) (h₀ δ ε P : ℝ) (D : Family n)
    (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ ∪ F) I)
    (hfree : Disjoint (univ.map σ ∪ univ.map τ) F) (hc : NodeScore I c) (hD : Shifted D)
    (hadm : ∀ T : Fin (a+b) → Row n, (∀ i, T i ∈ D) →
      t ≤ (univ.filter fun x => ∀ i, x ∉ T i).card)
    (hzero : ∑ i, c i = 0) (hmiss : univ \ (univ.map σ ∪ univ.map τ ∪ F) = H)
    (ht : H.card+z = t) (hz : J*(a+b)/q < z)
    (ha : q ≤ a) (hb : q ≤ b) (hra : 5*a ≤ 3*(a+b)) (hrb : 5*b ≤ 3*(a+b))
    (hP : 0 ≤ P) (he : 0 ≤ ε) (hδ : 0 ≤ δ) (hs : ε*P+h₀ ≤ δ*P/10)
    (hLM : 4*L ≤ M) (hMK : 8*M ≤ K) (hMg : 8*M ≤ g)
    (hm : m = (a+b)*K+z) (hn : N+z = (a*g-F.card)+(b*g-F.card))
    (hO : 4*((a+b)*g) ≤ 5*N) (hf : 4*F.card ≤ a*g) (hf' : 4*F.card ≤ b*g)
    (π : OrderPair m N) (p u : AdjacentRankCap) (d e : Bool) :
    let A := nodeOrder σ τ I c K g L M q J h₀ δ ε P D
    let x := artificialCappedBlock A F a p d π 0 0
    let y := artificialCappedBlock A F b u e (nodeReverse π) 0 0
    (z:ℤ) ≤ x+y →
    ((a+b:ℕ):ℝ)*δ*P/10 ≤ (∑ x ∈ F, c x) - ∑ y ∈ H, c y := by
  intro A x y hreach
  have hpos : 0 < z := lt_of_le_of_lt (Nat.zero_le _) hz
  have hu : x ≤ (a:ℤ)*L := (artificial_capped_block_bounds A F a p d π 0 0).2
  have hv : y ≤ (b:ℤ)*L := (artificial_capped_block_bounds A F b u e (nodeReverse π) 0 0).2
  have hab : a ≤ 4*b := by omega
  have hba : b ≤ 4*a := by omega
  have h₁ : (b:ℤ)*L ≤ a*(M:ℤ) := by exact_mod_cast (show b*L ≤ a*M by nlinarith)
  have h₂ : (a:ℤ)*L ≤ b*(M:ℤ) := by exact_mod_cast (show a*L ≤ b*M by nlinarith)
  have hx : A.lo a < x := by change -(a:ℤ)*M < x;rw [neg_mul];omega
  have hy : A.lo b < (z:ℤ)-x := by change -(b:ℤ)*M < _;rw [neg_mul];omega
  obtain ⟨ha₀,ha₁,ha₂,ha₃,ha₄⟩ := node_root_piece σ τ I F c K g L M q J h₀ δ ε P D
    hin hout hfree hc hD hra (by omega) hMK hMg (by omega) hO hf π p d x hx le_rfl
  obtain ⟨hb₀,hb₁,hb₂,hb₃,hb₄⟩ := node_root_piece σ τ I F c K g L M q J h₀ δ ε P D
    hin hout hfree hc hD hrb (by omega) hMK hMg (by omega) hO hf' (nodeReverse π) u e
    ((z:ℤ)-x) hy (show (z:ℤ)-x ≤ y by omega)
  have hd := (disjoint_union_left.mp hout).1.symm.mono_left hin
  obtain ⟨hd',heq⟩ := node_root_split σ τ hd π x ((z:ℤ)-x) hm hn (by omega) ha₀ hb₀ ha₁ hb₁
  refine node_root_surge I F H _ _ c K g L M q J h₀ δ ε P D hadm hzero hd'
    (by rw [heq];exact hmiss) ?_ ht hz ha hb hab hba hP he hδ hs ha₂ hb₂ ha₄ hb₄
  rw [add_mul]
  omega

end Window.Pairs
