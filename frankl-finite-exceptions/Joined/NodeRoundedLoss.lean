module

public import Joined.NodeLossStrip
public import Joined.NodeParentRoom
public import Joined.NodeRoundResidual

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def nodePoolEvent {n : ℕ} (I : Row n) (c : Fin n → ℝ) (K g L M q J : ℕ)
    (h₀ δ ε P : ℝ) (D : Family n) (b : ℕ) (i : ℤ) (X : Row n) : Prop :=
  q ≤ b ∧ X.card = b*(K+g) ∧ ((X ∩ I).card:ℤ) = b*((K:ℤ)+i) ∧
    ¬ nodePass I c K g L M q J h₀ δ ε P D b X ∧
    b*δ*P/((↑(5:ℕ):ℝ)*q) ≤ nodeResidual I c K b h₀ X ∧ nodeResidual I c K b h₀ X ≤ (↑(2:ℕ):ℝ)*b*δ*P

theorem node_rounded_loss {m N n a b r : ℕ}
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
    (C : ℝ) (hC : 0 ≤ C) (hcoef : ∀ x, |c x| ≤ C) (hs : 2*C+1 ≤ δ*P/(20*q))
    (p t : AdjacentRankCap) (π : GreedyOrderPair m N) (z : ℤ) :
    let A := nodeOrder σ τ I c K g L M q J h₀ δ ε P D
    let B := ((a+b:ℕ):ℤ)
    let i := (z+B-1)/B
    let U := chainBlock (π.2.1.toEmbedding.trans σ) (π.2.2.toEmbedding.trans τ)
      0 0 ((a+b)*K) ((a+b)*g-(R∪S).card) (B*i) ∪ (R∪S)
    let T := nodeRaw A (R ∪ S) (a+b) π.2
    T < z → z ≤ nodeReplace A q (a+b) T (nodeGreedy A R S a b p t π) →
      i ∈ Ioc (-(L:ℤ)) L ∧ nodePoolEvent I c K g L M q J h₀ δ ε P D (a+b) i U := by
  intro A B i U T hz hv
  obtain ⟨hb,hl,hu,_,_,hx,hy⟩ := node_loss_strip σ τ I R S c K g L M q J h₀ δ ε P D
    hin hout hfree hRS hc hD hq ht hab hba hm hP he hed hrows hMK hMg hI hO hrg hR hS p t π z hz hv
  have hb' : 0 < B := by dsimp [B]; omega
  obtain ⟨hi,hz',hw,hw'⟩ := node_round_clip B z L hb' hl hu
  have hf : 4*(R∪S).card ≤ (a+b)*g := by rw [card_union_of_disjoint hRS,Nat.add_mul]; omega
  have hlm : L ≤ M := by rw [hm]; nlinarith
  have hl' : -(B*M) ≤ z := le_trans (neg_le_neg (mul_le_mul_of_nonneg_left
    (show (L:ℤ) ≤ M by exact_mod_cast hlm) hb'.le)) hl.le
  have fit (j : ℤ) (hj : j ∈ Icc z (B*i)) :=
    node_parent_room hrows hlm hMK hMg hI hO hf j (hl'.trans (mem_Icc.mp hj).1)
      ((mem_Icc.mp hj).2.trans hw')
  let α := π.2.1.toEmbedding.trans σ
  let β := π.2.2.toEmbedding.trans τ
  have hα : univ.map α ⊆ I := by rw [show univ.map α = univ.map σ from permuted_order_labels _ _]; exact hin
  have hβ : univ.map β = univ.map τ := permuted_order_labels _ _
  have ho : Disjoint (univ.map β ∪ (R∪S)) I := by rwa [hβ]
  have hd : Disjoint (univ.map β) (R∪S) := by rw [hβ]; exact hfree.mono_left subset_union_right
  have hF : (R∪S).card ≤ (a+b)*g := by omega
  have hr := node_rank_continuity α β I (R∪S) hα ho hd (a+b) K g h₀ C c hcoef hF z (B*i) hz' fit
  obtain ⟨hc',hi'⟩ := node_block_counts α β I (R∪S) hα ho hd (a+b) K g 0 0 (B*i) hF
    (fit _ (mem_Icc.mpr ⟨hz',le_rfl⟩))
  refine ⟨hi,hb,hc',hi'.trans ?_,node_raw_failure A (R∪S) (a+b) π.2 (B*i) (hz.trans_le hz') hw',?_⟩
  · rw [Nat.cast_mul,mul_add]
  have hδ : 0 ≤ δ := by
    have hq' : (0:ℝ) < q := by positivity
    exact (mul_nonneg he (by positivity : (0:ℝ) ≤ 100*q)).trans ((le_div_iff₀ (by positivity)).mp hed)
  have h := node_round_residual B z (B*i) hb' q δ P (2*C+1) (by exact_mod_cast hq)
    hδ hP (by positivity) hs _ _ hr hw
  rw [show (B:ℝ) = ((a+b:ℕ):ℝ) by simp [B]] at h
  simpa only [Nat.cast_ofNat] using h hx hy

end Window.Pairs
