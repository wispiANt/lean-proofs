module

public import Joined.NodeCentered
public import Joined.NodeEndpointBias
public import Joined.NodeLeafMoments
public import Joined.NodeLeafSizes
public import Joined.NodeThreeBias
public import Joined.NodeTripleBias
public import Joined.NodeTripleLaw
public import Joined.NodeVariance
public import Joined.TripleClipLaw
public import Joined.TripleCutoffDistribution
public import Joined.TripleDesignMixture
public import Joined.TripleDesignSizes
public import Joined.TripleDesignVariance
public import Joined.TripleExtendLaw
public import Joined.TripleGroupDraws
public import Joined.TripleNestedScore
public import Joined.TriplePartitionMean
public import Joined.TriplePartitionMoment
public import Joined.TriplePartitionScore

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 5000000

theorem node_bias_leaf (Z Y d : ℝ) (hZ : 0 ≤ Z) (hY : 1 ≤ Y) (hd : 0 < d) :
    ∃ U V : ℝ, 0 ≤ U ∧ 1 ≤ V ∧ ∀ {Ω : Type*} [Fintype Ω] {m N n r : ℕ}
    (mass : Ω → ℝ) (hmass : ∀ x, 0 ≤ mass x)
    (σ : Ω → Fin m ↪ Fin n) (τ : Ω → Fin N ↪ Fin n) (I : Row n) (Q : Finset ℕ → Ω → Row n)
    (u : Finset ℕ) (z : ℕ → ℕ)
    (c : Fin n → ℝ) (K g L M q J : ℕ) (h₀ δ ε P : ℝ) (D : Family n)
    (hunit : ∑ x, mass x = 1) (hq : 3 < q) (S W W₀ H₀ : ℝ)
    (hs : NodeLeafScales m N r K g L M P S W W₀ Y d)
    (hc : NodeScore I c) (hD : Shifted D) (hi : ∑ i ∈ I, c i = 0) (ho : ∑ i ∈ Iᶜ, c i = 0)
    (hz : ∀ i, |c i| ≤ Z) (hss : (∑ i, c i^2) ≤ r*S^2) (hδε : -ε ≤ δ)
    (D₁ : ℝ) (hbias : NodeLeafBias mass σ τ Q u c K g L M h₀ ε P D₁)
    (hu : u.card = 3) (hpool : NodeLeafPools σ τ I Q u z g r W) (hH : 0 ≤ H₀)
    (hmom : NodeLeafMoments mass σ τ Q u z K g L M (modifiedRows I c K h₀ δ ε P D) H₀ S),
    ∃ (i j t : ℕ) (A C R : Row m) (B E T : Row N), i ∈ u ∧ j ∈ u ∧ t ∈ u ∧
      i ≠ j ∧ i ≠ t ∧ j ≠ t ∧ A.card = K ∧ C.card = K ∧ R.card = K ∧
      B.card+z i = g ∧ E.card+z j = g ∧ T.card+z t = g ∧
      Disjoint A C ∧ Disjoint B E ∧ Disjoint (A ∪ C) R ∧ Disjoint (B ∪ E) T ∧
    let F := Q {i}
    let G := Q {j}
    let H := Q {t}
    let cap := 3*H₀+3*D₁
    let l := -(M:ℤ)
    let h := (L:ℤ)
    let O x := nodeOrder (σ x) (τ x) I c K g L M q J h₀ δ ε P D
    let f x U := nodeTrial (σ x) (τ x) U M (modifiedRows I c K h₀ δ ε P D)
    let a x := nodeCentered (σ x) c
    let b x := nodeCentered (τ x) c
    let v x := nodeVariance (σ x) (τ x) c r P
    let row x X B' F' := tripleRow X B' l h (f x F') (a x) (b x) P (normalizedTilt d (v x))
    let goal x := row x A B (F x) + row x C E (G x) + row x R T (H x)
    ∃ p : Ω → AdjacentRankCap,
      (∑ x, mass x * goal x) - U*(1+cap) ≤
        ∑ x, mass x * nodeEval (O x) (Q u x) u.card (p x) (fun i => (i:ℝ)) ∧
      (∑ x, mass x * nodeEval (O x) (Q u x) u.card (p x) (fun i => |(i:ℝ)|^(16:ℝ))) ≤
        V*(1+cap)*P^16 := by
  obtain ⟨U,V,hU,hV,comp⟩ := node_triple_bias Z Y d hZ hY hd
  refine ⟨U,V,hU,hV,?_⟩
  intro Ω _ m N n r mass hmass σ τ I Q u z c K g L M q J h₀ δ ε P D hunit hq S W W₀ H₀ hs
    hc hD hi ho hz hss hδε D₁ hbias hu hpool hH hmom
  obtain ⟨hr,_,_,_,hm,hn,_,_,_,_,_,_,_,_,_,hs₁,hs₂,_⟩ := id hs
  obtain ⟨i,j,t,A,C,R,B,E,T,h₁,h₂,h₃,hij,hit,hjt,ha,hc',hr',hb,he',ht,hac,hbe,har,hbt,hq'⟩ :=
    node_leaf_triple (k:=K) hpool hu (by nlinarith) (by nlinarith)
  refine ⟨i,j,t,A,C,R,B,E,T,h₁,h₂,h₃,hij,hit,hjt,ha,hc',hr',hb,he',ht,hac,hbe,har,hbt,?_⟩
  intro F G H cap l h O f a b v row goal
  have hw (i) (hi : i ∈ u) (x : Ω) : ((Q {i} x).card:ℝ) ≤ W := by
    rw [(hpool.1 i hi).2.2]; exact (hpool.1 i hi).2.1
  let shift (F : Ω → Row n) (x : Ω) := (max (nodeBias (σ x) (τ x) (F x) c K g (-(M:ℤ)))
    (nodeBias (σ x) (τ x) (F x) c K g L)+h₀+ε*P)/P
  simp only [NodeLeafBias,Nat.cast_ofNat] at hbias
  obtain ⟨e,he,havg⟩ := node_three_bias mass hmass (shift F) (shift G) (shift H) D₁
    (hbias i h₁) (hbias j h₂) (hbias t h₃)
  have hp : 0 < P := by linarith
  have hresult := comp univ mass (fun x _ => hmass x) σ τ I F G H
    (fun _ => A) (fun _ => C) (fun _ => R) (fun _ => B) (fun _ => E) (fun _ => T)
    c K g L M q J h₀ δ ε P D hunit hq S W W₀ cap hs hc hD hi ho hz hss hδε e
    (by
      intro x _ X hX
      apply (div_le_iff₀ hp).mp
      rcases hX with rfl|rfl|rfl
      · exact (he x).1
      · exact (he x).2.1
      · exact (he x).2.2)
    (fun x _ => ⟨(hpool.2.1 x).2.2.2.1,(hpool.2.1 x).2.2.2.2.1,hw i h₁ x,hw j h₂ x,hw t h₃ x⟩)
    (by
      intro x _
      obtain ⟨hs',hdis,hd',_,_,hsize⟩ := hpool.2.1 x
      rw [(hq' x).1] at hdis hd' hsize
      rw [hu] at hsize
      refine ⟨hs',hdis,hd',(hq' x).2.1,(hq' x).2.2,hac,hbe,har,hbt,ha,hc',hr',?_,?_,?_,hsize⟩
      · unfold F; rw [(hpool.1 i h₁).2.2]; exact hb
      · unfold G; rw [(hpool.1 j h₂).2.2]; exact he'
      · unfold H; rw [(hpool.1 t h₃).2.2]; exact ht)
    (by
      simp only [mul_add, sum_add_distrib]
      have hm := add_le_add (add_le_add (hmom i h₁ A B ha hb) (hmom j h₂ C E hc' he'))
        (hmom t h₃ R T hr' ht)
      have hB := mul_le_mul_of_nonneg_right havg (show 0 ≤ P^16 by positivity)
      rw [sum_mul] at hB
      simp only [mul_assoc] at hB
      refine (add_le_add hm hB).trans ?_
      unfold cap
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hs₂ 16) hH])
  have hqeq : Q u = fun x => F x ∪ G x ∪ H x := funext fun x => (hq' x).1
  rw [hu,hqeq]
  exact hresult


end Window.Pairs
