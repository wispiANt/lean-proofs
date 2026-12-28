module

public import Joined.NodeDesignLawCap
public import Joined.NodeTrialPair
public import Joined.PairSurvival

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_pair_law {Ω : Type*} {m N n r : ℕ}
    (s : Finset Ω) (mass : Ω → ℝ) (hmass : ∀ x ∈ s, 0 ≤ mass x)
    (σ : Ω → Fin m ↪ Fin n) (τ : Ω → Fin N ↪ Fin n) (I : Row n) (F G : Ω → Row n)
    (A C : Ω → Row m) (B E : Ω → Row N)
    (c : Fin n → ℝ) (K g L M q J : ℕ) (h₀ δ ε P : ℝ) (D : Family n)
    (hb : 2 < q) (hrows : 5*2 ≤ 3*r) (hLM : L ≤ M) (hMK : 8*M ≤ K) (hMg : 8*M ≤ g)
    (hI : r*K ≤ m) (hO : 4*(r*g) ≤ 5*N)
    (hvalid : ∀ x ∈ s, univ.map (σ x) ⊆ I ∧ Disjoint (univ.map (τ x) ∪ (F x ∪ G x)) I ∧
      Disjoint (univ.map (σ x) ∪ univ.map (τ x)) (F x ∪ G x) ∧ Disjoint (F x) (G x) ∧
      Disjoint (A x) (C x) ∧ Disjoint (B x) (E x) ∧
      (A x).card = K ∧ (C x).card = K ∧ (B x).card+(F x).card = g ∧
      (E x).card+(G x).card = g ∧ 4*(F x ∪ G x).card ≤ 2*g) (μ : ℤ → ℝ) :
    let l := -(M:ℤ)+ -(M:ℤ)
    let h := (L:ℤ)+L
    let O x := nodeOrder (σ x) (τ x) I c K g L M q J h₀ δ ε P D
    let f x R := nodeTrial (σ x) (τ x) R M (modifiedRows I c K h₀ δ ε P D)
    (∃ ν : Ω → ℤ → ℝ, (∀ x ∈ s, (∀ i ∈ Icc l h, 0 ≤ ν x i) ∧
      (∑ i ∈ Icc l h, ν x i) = 1 ∧ ∀ i ∈ Icc l h,
        (∑ z ∈ Icc i h, ν x z) ≤ pairSurvival (A x) (C x) (B x) (E x) (-(M:ℤ)) L
          (f x (F x)) (f x (G x)) i) ∧ ∀ i, μ i = ∑ x ∈ s, mass x * ν x i) →
    ∃ p : Ω → AdjacentRankCap,
      (∑ x ∈ s, mass x * nodeEval (O x) (F x ∪ G x) 2 (p x) (fun i => (i:ℝ))) =
        (∑ i ∈ Icc l h, (i:ℝ)*μ i) ∧
      ∀ t : ℝ, 1 ≤ t → (∑ x ∈ s, mass x * nodeEval (O x) (F x ∪ G x) 2 (p x) (fun i => |(i:ℝ)|^t)) ≤
        ∑ i ∈ Icc l h, μ i*|(i:ℝ)|^t := by
  classical
  intro l h O f hm
  let j x := triplePartitionTest (A x) (C x) (B x) (E x) (-(M:ℤ)) L (f x (F x)) (f x (G x))
  have cap := node_design_law_cap s mass hmass σ τ I (fun x => F x ∪ G x) (fun x => A x ∪ C x)
    (fun x => B x ∪ E x) c K g L M q J h₀ δ ε P D j hb hrows hLM hMK hMg hI hO
  have hl : -(↑(2:ℕ):ℤ)*M = l := by unfold l; omega
  have hh : (↑(2:ℕ):ℤ)*L = h := by unfold h; omega
  specialize cap (by
    intro x hx
    obtain ⟨hin,hout,hfree,hfg,hac,hbe,ha,hc,hb',he,hsize⟩ := hvalid x hx
    rw [disjoint_union_left,disjoint_union_left] at hout
    have hd := Disjoint.mono_left hin hout.1.symm
    have hu := (disjoint_union_right.mp (disjoint_union_left.mp hfree).2)
    refine ⟨node_trial_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hfree hfg
      (node_trial_single _ _ _ _ _ _ _ _ _ _ _ hin (disjoint_union_left.mpr ⟨hout.1,hout.2.1⟩) hu.1 ha hb')
      (node_trial_single _ _ _ _ _ _ _ _ _ _ _ hin (disjoint_union_left.mpr ⟨hout.1,hout.2.2⟩) hu.2 hc he),?_,?_,hsize⟩
    · rw [card_union_of_disjoint hac]; omega
    · rw [card_union_of_disjoint hbe,card_union_of_disjoint hfg]; omega) μ
  dsimp only at cap
  rw [hl,hh] at cap
  apply cap
  obtain ⟨ν,hn,he⟩ := hm
  refine ⟨ν,fun x hx => ⟨(hn x hx).1,(hn x hx).2.1,?_⟩,he⟩
  intro i hi
  refine ((hn x hx).2.2 i (Ioc_subset_Icc_self hi)).trans ?_
  unfold pairSurvival
  dsimp only
  rw [show max (-(M:ℤ)+ -M) (min i ((L:ℤ)+L)) = i by
    rw [mem_Ioc] at hi; unfold l h at hi; omega]
  rw [Real.coe_toNNReal]
  · simp only [j,triplePartitionTest,decide_eq_true_eq]
    exact le_rfl
  · exact LastTools.smean_nonneg fun _ _ _ => LastTools.smean_nonneg fun _ _ _ => by
      unfold trialPartitionBit
      split <;> norm_num

end Window.Pairs
