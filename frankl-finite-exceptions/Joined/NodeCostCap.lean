module

public import Joined.ArtificialLocalCap
public import Joined.NodeCost
public import Joined.NodeOrder

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_cost_cap (h : ℝ) (hh : 2 < h) (hhp : h < 256/127) :
    ∃ η : ℝ, 0 < η ∧ ∀ {m N n a b r : ℕ}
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
    (hσ : StrictMono σ) (hτ : StrictMono τ) (ha : 0 < a) (hb : 0 < b)
    (hM : 0 < M) (hlarge : 8000 ≤ (a+b)*K) (hsmall : δ*P-h₀ ≤ L/2)
    (hη : (2+(M:ℝ)+L)/K ≤ η) (p t : AdjacentRankCap),
    let A := nodeOrder σ τ I c K g L M q J h₀ δ ε P D
    let μ := nodeEval A R a p
    let ν := nodeEval A S b t
    let E := rankEnergy μ h + rankEnergy ν h
    let C₁ := 130*completedMergerMeanError 2300000 h
    let idR := fun i : ℤ => (i:ℝ)
    let B := ((a+b:ℕ):ℝ)
    ∃ (cap : AdjacentRankCap) (loss : ℝ), 0 ≤ loss ∧
      loss ≤ B*nodeCost σ τ I (R∪S) c K g L M q J h₀ δ ε P D (a+b) ∧
      let law := nodeEval A (R ∪ S) (a+b) cap
      μ idR + ν idR ≤ law idR + loss + C₁/K*(E/B) ∧
      rankEnergy law h ≤ (3/2:ℝ)*E + (92/3:ℝ)*((2*B*M)^(h-1)*loss)^(2/h) := by
  obtain ⟨η,hη',h⟩ := artificial_local_cap h hh hhp
  refine ⟨η,hη',?_⟩
  intro m N n a b r σ τ I R S c K g L M q J h₀ δ ε P D hin hout hfree hRS hc hD hq ht hab
    hba hm hP he hed hrows hMK hMg hI hO hrg hR hS C hC hcoef hs hσ hτ ha hb hM hlarge
    hsmall hη p t A μ ν E C₁ idR B
  have hout' : Disjoint (univ.map τ) I := hout.mono_left subset_union_left
  have hd := (hout'.mono_right hin).symm
  have hsep : ∀ x ∈ univ.map σ, ∀ y ∈ univ.map τ, x < y :=
    fun x hx y hy => hc.1 x (hin hx) y (fun h => disjoint_left.mp hout' hy h)
  have hLM : L ≤ M := by nlinarith
  have hvalid := node_order_valid σ τ I c K g L M q J h₀ δ ε P D hc hD
  obtain ⟨hz,hz',cap,hcap⟩ := h A hd hsep hvalid hσ hτ R S hfree ha hb (by change 0 < K;omega)
    hab hba hrows hLM hMK hMg hI hO hlarge hrg hR hS q hM p t hη
  refine ⟨cap,_,add_nonneg hz hz',?_,hcap⟩
  have hF : 4*(R∪S).card ≤ (a+b)*g := by
    rw [card_union_of_disjoint hRS,add_mul];omega
  have hbottom := node_bottom_cost σ τ I R S c K g L M q J h₀ δ ε P D hin hout
    (hfree.mono_left subset_union_right) hrows hLM hMK hMg hI hO hF hsmall p t
  have hrank := node_pool_cost σ τ I R S c K g L M q J h₀ δ ε P D hin hout hfree hRS hc hD
    hq ht hab hba hm hP he hed hrows hMK hMg hI hO hrg hR hS C hC hcoef hs (by omega) p t
  dsimp only at hbottom hrank
  unfold nodeCost
  rw [mul_add]
  apply add_le_add
  · refine hbottom.trans_eq ?_
    simp only [nodePoolMean,LastTools.smean,nodeBottomIndicator,Nat.cast_ofNat,
      ArtificialOrder.hi,nodeOrder,mul_neg,slice]
    rw [← mul_assoc B,show B*(2*M) = 2*B*M by ring]
    congr 1
    refine expect_congr rfl fun X _ => expect_congr rfl fun Y _ => ?_
    split_ifs <;> rfl
  · have hB : (0:ℝ) < B := by unfold B;positivity
    rw [Int.cast_natCast] at hrank
    rw [mul_comm B]
    exact (div_le_iff₀ hB).mp hrank

end Window.Pairs
