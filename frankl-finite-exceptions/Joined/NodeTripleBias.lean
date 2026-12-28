module

public import Joined.NodeBiasFloor
public import Joined.NodeCentered
public import Joined.NodeLeafSizes
public import Joined.NodeTripleLaw
public import Joined.NodeVariance
public import Joined.TripleBiasConditionalLaw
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

theorem node_triple_bias (Z Y d : ℝ) (hZ : 0 ≤ Z) (hY : 1 ≤ Y) (hd : 0 < d) :
    ∃ U V : ℝ, 0 ≤ U ∧ 1 ≤ V ∧ ∀ {Ω : Type*} {m N n r : ℕ}
    (s : Finset Ω) (mass : Ω → ℝ) (hmass : ∀ x ∈ s, 0 ≤ mass x)
    (σ : Ω → Fin m ↪ Fin n) (τ : Ω → Fin N ↪ Fin n) (I : Row n) (F G H : Ω → Row n)
    (A C R : Ω → Row m) (B E T : Ω → Row N)
    (c : Fin n → ℝ) (K g L M q J : ℕ) (h₀ δ ε P : ℝ) (D : Family n)
    (hunit : ∑ x ∈ s, mass x = 1) (hq : 3 < q) (S W W₀ cap : ℝ)
    (hs : NodeLeafScales m N r K g L M P S W W₀ Y d)
    (hc : NodeScore I c) (hD : Shifted D) (hi : ∑ i ∈ I, c i = 0) (ho : ∑ i ∈ Iᶜ, c i = 0)
    (hz : ∀ i, |c i| ≤ Z) (hss : (∑ i, c i^2) ≤ r*S^2) (hδε : -ε ≤ δ)
    (e : Ω → ℝ)
    (he : ∀ x ∈ s, ∀ U : Row n, U = F x ∨ U = G x ∨ U = H x →
      max (nodeBias (σ x) (τ x) U c K g (-(M:ℤ))) (nodeBias (σ x) (τ x) U c K g L)
        +h₀+ε*P ≤ e x*P)
    (hw : ∀ x ∈ s, ((I \ univ.map (σ x)).card:ℝ) ≤ r*W ∧
      ((Iᶜ \ univ.map (τ x)).card:ℝ) ≤ r*W ∧ ((F x).card:ℝ) ≤ W ∧
      ((G x).card:ℝ) ≤ W ∧ ((H x).card:ℝ) ≤ W)
    (hvalid : ∀ x ∈ s, univ.map (σ x) ⊆ I ∧ Disjoint (univ.map (τ x) ∪ (F x ∪ G x ∪ H x)) I ∧
      Disjoint (univ.map (σ x) ∪ univ.map (τ x)) (F x ∪ G x ∪ H x) ∧
      Disjoint (F x) (G x) ∧ Disjoint (F x ∪ G x) (H x) ∧
      Disjoint (A x) (C x) ∧ Disjoint (B x) (E x) ∧ Disjoint (A x ∪ C x) (R x) ∧
      Disjoint (B x ∪ E x) (T x) ∧ (A x).card = K ∧ (C x).card = K ∧ (R x).card = K ∧
      (B x).card+(F x).card = g ∧ (E x).card+(G x).card = g ∧ (T x).card+(H x).card = g ∧
      4*(F x ∪ G x ∪ H x).card ≤ 3*g),
    let l := -(M:ℤ)
    let h := (L:ℤ)
    let O x := nodeOrder (σ x) (τ x) I c K g L M q J h₀ δ ε P D
    let f x U := nodeTrial (σ x) (τ x) U M (modifiedRows I c K h₀ δ ε P D)
    let a x := nodeCentered (σ x) c
    let b x := nodeCentered (τ x) c
    let v x := nodeVariance (σ x) (τ x) c r P
    let ψ (i : ℤ) := (i.natAbs:ℝ)^16
    let moment x := trialCutoffAverage (A x) (B x) l h (f x (F x)) ψ +
      trialCutoffAverage (C x) (E x) l h (f x (G x)) ψ +
      trialCutoffAverage (R x) (T x) l h (f x (H x)) ψ + Real.exp (6*e x)*P^16
    let row x X B' F' := tripleRow X B' l h (f x F') (a x) (b x) P (normalizedTilt d (v x))
    let goal x := row x (A x) (B x) (F x) + row x (C x) (E x) (G x) + row x (R x) (T x) (H x)
    (∑ x ∈ s, mass x * moment x) ≤ cap*P^16 →
    ∃ p : Ω → AdjacentRankCap,
      (∑ x ∈ s, mass x * goal x) - U*(1+cap) ≤
        ∑ x ∈ s, mass x * nodeEval (O x) (F x ∪ G x ∪ H x) 3 (p x) (fun i => (i:ℝ)) ∧
      (∑ x ∈ s, mass x * nodeEval (O x) (F x ∪ G x ∪ H x) 3 (p x) (fun i => |(i:ℝ)|^(16:ℝ))) ≤
        V*(1+cap)*P^16 := by
  obtain ⟨U,V,hU,hV,cmp⟩ := triple_bias_conditional_law (2*Z) (2*Y) d (by positivity) (by linarith) hd
  refine ⟨U,V,hU,hV,?_⟩
  intro Ω m N n r s mass hmass σ τ I F G H A C R B E T c K g L M q J h₀ δ ε P D
    hunit hq S W W₀ cap hs hc hD hi ho hz hss hδε e he hw hvalid l h O f a b v ψ moment row goal hm
  have hs' := hs
  simp only [NodeLeafScales,Nat.cast_ofNat] at hs'
  obtain ⟨hr,hl,hk,hg,hI,hO,_,_,_,_,_,_,_,_,_,hS,hSP,hsmall,hw₀,_⟩ := hs'
  have hp : 0 < P := by linarith
  specialize cmp s mass hmass hunit (fun _ => Fin m) (fun _ => Fin N) A C R B E T
    l h (by unfold l; omega) (by unfold h; omega) (by unfold l h; omega)
    (fun x => f x (F x)) (fun x => f x (G x)) (fun x => f x (H x)) a b r P cap
    (by linarith) (fun _ => (m:ℝ)/r) (fun _ => (N:ℝ)/r) v e
  obtain ⟨μ,_,_,hcond,_,_,hpow,hmean⟩ := cmp (by
    intro x hx
    obtain ⟨hin,hout,hfree,_,_,hac,hbe,har,hbt,ha,hc',hr',hb,he',ht,_⟩ := hvalid x hx
    obtain ⟨h₁,h₂,hf,hg',hh⟩ := hw x hx
    simp only [disjoint_union_left] at hout
    rw [disjoint_union_left] at hfree
    simp only [disjoint_union_right] at hfree
    have of' := disjoint_union_left.mpr ⟨hout.1,hout.2.1.1⟩
    have og := disjoint_union_left.mpr ⟨hout.1,hout.2.1.2⟩
    have oh := disjoint_union_left.mpr ⟨hout.1,hout.2.2⟩
    have hτ : univ.map (τ x) ⊆ Iᶜ := fun _ hy => mem_compl.mpr (disjoint_left.mp hout.1 hy)
    obtain ⟨hca,hcb,hba,hbb,_,hv,hv'⟩ := node_variance _ _ _ hin hτ c hi ho r P S Z d
      (by exact_mod_cast (show 1 ≤ r by omega)) hp hZ hd.le hz hss hsmall
    obtain ⟨_,_,him,hom⟩ := node_leaf_sizes hs (B x).card (E x).card (T x).card
      ⟨by omega,by rw [show g-(B x).card = (F x).card by omega];exact hf⟩
      ⟨by omega,by rw [show g-(E x).card = (G x).card by omega];exact hg'⟩
      ⟨by omega,by rw [show g-(T x).card = (H x).card by omega];exact hh⟩
    refine ⟨hac,hbe,har,hbt,
      node_trial_test _ _ _ _ hin of' hfree.2.1.1 c K L M h₀ δ ε P D hc hD _ _,
      node_trial_test _ _ _ _ hin og hfree.2.1.2 c K L M h₀ δ ε P D hc hD _ _,
      node_trial_test _ _ _ _ hin oh hfree.2.2 c K L M h₀ δ ε P D hc hD _ _,
      hca,hcb,hba,hbb,?_,?_,hv,hv',?_,?_,?_⟩
    · rw [Fintype.card_fin,ha,hc',hr']; exact him
    · rw [Fintype.card_fin]; exact hom
    · exact node_bias_floor _ _ _ _ hin of' hfree.2.1.1 c K g L M h₀ δ ε P (e x) D _ _ ha hb
        hp hδε (he x hx _ (Or.inl rfl))
    · exact node_bias_floor _ _ _ _ hin og hfree.2.1.2 c K g L M h₀ δ ε P (e x) D _ _ hc' he'
        hp hδε (he x hx _ (Or.inr (Or.inl rfl)))
    · exact node_bias_floor _ _ _ _ hin oh hfree.2.2 c K g L M h₀ δ ε P (e x) D _ _ hr' ht
        hp hδε (he x hx _ (Or.inr (Or.inr rfl)))) hm
  obtain ⟨p,hp₁,hp₂⟩ := node_triple_law s mass hmass σ τ I F G H A C R B E T c K g L M q J
    h₀ δ ε P D hq (by omega) (by omega) hk hg hI hO hc hD hvalid μ hcond
  refine ⟨p,?_,(hp₂ 16 (by norm_num)).trans ?_⟩
  · rw [hp₁]
    exact hmean.trans_eq (sum_congr rfl fun _ _ => mul_comm _ _)
  · simpa only [Real.rpow_ofNat,Nat.cast_natAbs,Int.cast_abs] using hpow


end Window.Pairs
