module

public import Joined.NodeGreedyPool
public import Joined.NodeJoinFailure
public import Joined.NodeRawFailure

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_loss_strip {m N n a b r : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (I R S : Row n)
    (c : Fin n → ℝ) (K g L M q J : ℕ) (h₀ δ ε P : ℝ) (D : Family n)
    (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ ∪ (R∪S)) I)
    (hfree : Disjoint (univ.map σ ∪ univ.map τ) (R∪S)) (hRS : Disjoint R S)
    (hc : NodeScore I c) (hD : Shifted D)
    (hq : 2 ≤ q) (ht : (a < q ∧ b < q ∧ a+b ≤ q+2) ∨ (q ≤ a ∧ q ≤ b))
    (hab : a ≤ 4*b) (hba : b ≤ 4*a)
    (hm : M = 10*q*L) (hP : 0 ≤ P) (he : 0 ≤ ε) (hed : ε ≤ δ/(100*q))
    (hrows : 5*(a+b) ≤ 3*r) (hMK : 8*M ≤ K) (hMg : 8*M ≤ g)
    (hI : r*K ≤ m) (hO : 4*(r*g) ≤ 5*N) (hrg : 8 ≤ r*g)
    (hR : 4*R.card ≤ a*g) (hS : 4*S.card ≤ b*g)
    (p t : AdjacentRankCap) (π : GreedyOrderPair m N) (z : ℤ) :
    let A := nodeOrder σ τ I c K g L M q J h₀ δ ε P D
    let U := chainBlock (π.2.1.toEmbedding.trans σ) (π.2.2.toEmbedding.trans τ)
      0 0 ((a+b)*K) ((a+b)*g-(R∪S).card) z ∪ (R∪S)
    let T := nodeRaw A (R ∪ S) (a+b) π.2
    T < z → z ≤ nodeReplace A q (a+b) T (nodeGreedy A R S a b p t π) →
      q ≤ a+b ∧ -A.hi (a+b) < z ∧ z ≤ A.hi (a+b) ∧
      ((U ∩ I).card:ℤ) = (((a+b)*K:ℕ):ℤ)+z ∧
      ¬ A.test (a+b) U ∧ (a+b:ℕ)*δ*P/(4*q) ≤ nodeResidual I c K (a+b) h₀ U ∧
      nodeResidual I c K (a+b) h₀ U < (a+b:ℕ)*δ*P := by
  intro A U T hz hv
  obtain ⟨hT,_,hle,hmax⟩ := node_greedy_bounds A R S a b q p t π
  have hl := (mem_Icc.mp hT).1.trans hz.le
  have hg := hv.trans hle
  have hi := hg.trans hmax
  have hf : ¬ A.test (a+b) U := node_raw_failure A (R ∪ S) (a+b) π.2 z hz hi
  have hsep : ∀ x ∈ univ.map σ, ∀ y ∈ univ.map τ, x < y := by
    intro x hx y hy
    exact hc.1 x (hin hx) y (disjoint_left.mp hout (mem_union_left _ hy))
  have hlm : L ≤ M := by rw [hm]; nlinarith
  obtain ⟨hu,X,Y,hxy,hd,hX,hY,hx,hy⟩ := node_greedy_pool A I R S hin hout hfree hRS hsep
    (node_order_valid σ τ I c K g L M q J h₀ δ ε P D hc hD) (fun _ _ h => Or.inl h)
    hrows hlm hMK hMg hI hO hrg hR hS p t π z hl hg
  change X ∪ Y = U at hxy
  have hf' : ¬ A.test (a+b) (X ∪ Y) := by rwa [hxy]
  obtain ⟨hsize,hcase⟩ := node_join_failure I c K g L M q J h₀ δ ε P D X Y hq ht hab hba hm
    (by omega) hP he hed hd hX hY hx hy hf'
  have hmz : -A.hi (a+b) < z := by
    by_contra! hn
    have hh : q ≤ a+b ∧ T < -A.hi (a+b) := ⟨hsize,hz.trans_le hn⟩
    rw [nodeReplace,ite_eq_left hh] at hv
    exact hz.not_ge (hv.trans (mem_Icc.mp hT).1)
  refine ⟨hsize,hmz,hi,hu,hf,?_⟩
  rw [hxy] at hcase
  apply hcase.resolve_right
  change ((U ∩ I).card:ℤ) = (((a+b)*K:ℕ):ℤ)+z at hu
  change -((↑(a+b:ℕ):ℤ)*L) < z at hmz
  have h : -((↑(a+b:ℕ):ℤ)*L) < ((U ∩ I).card:ℤ) - ((↑(a+b:ℕ):ℤ)*K) := by
    rw [hu,Nat.cast_mul]; omega
  rw [not_le,neg_mul]
  exact_mod_cast (show -(↑((a+b):ℕ)* (L:ℝ)) < ((U ∩ I).card:ℝ) - (a+b:ℕ)*K by
    exact_mod_cast h)

end Window.Pairs
