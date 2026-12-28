module

public import Joined.NodeDesignLawCap
public import Joined.NodeTrialPair
public import Joined.NodeTrialTriple

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_triple_law {Ω : Type*} {m N n r : ℕ}
    (s : Finset Ω) (mass : Ω → ℝ) (hmass : ∀ x ∈ s, 0 ≤ mass x)
    (σ : Ω → Fin m ↪ Fin n) (τ : Ω → Fin N ↪ Fin n) (I : Row n) (F G H : Ω → Row n)
    (A C R : Ω → Row m) (B E T : Ω → Row N)
    (c : Fin n → ℝ) (K g L M q J : ℕ) (h₀ δ ε P : ℝ) (D : Family n)
    (hb : 3 < q) (hrows : 5*3 ≤ 3*r) (hLM : L ≤ M) (hMK : 8*M ≤ K) (hMg : 8*M ≤ g)
    (hI : r*K ≤ m) (hO : 4*(r*g) ≤ 5*N)
    (hc : NodeScore I c) (hD : Shifted D)
    (hvalid : ∀ x ∈ s, univ.map (σ x) ⊆ I ∧ Disjoint (univ.map (τ x) ∪ (F x ∪ G x ∪ H x)) I ∧
      Disjoint (univ.map (σ x) ∪ univ.map (τ x)) (F x ∪ G x ∪ H x) ∧
      Disjoint (F x) (G x) ∧ Disjoint (F x ∪ G x) (H x) ∧
      Disjoint (A x) (C x) ∧ Disjoint (B x) (E x) ∧ Disjoint (A x ∪ C x) (R x) ∧
      Disjoint (B x ∪ E x) (T x) ∧ (A x).card = K ∧ (C x).card = K ∧ (R x).card = K ∧
      (B x).card+(F x).card = g ∧ (E x).card+(G x).card = g ∧ (T x).card+(H x).card = g ∧
      4*(F x ∪ G x ∪ H x).card ≤ 3*g) (μ : ℤ → ℝ) :
    let l := -(M:ℤ)+ -(M:ℤ)
    let h := (L:ℤ)+L
    let O x := nodeOrder (σ x) (τ x) I c K g L M q J h₀ δ ε P D
    let f x U := nodeTrial (σ x) (τ x) U M (modifiedRows I c K h₀ δ ε P D)
    let j x := triplePartitionTest (A x) (C x) (B x) (E x) (-(M:ℤ)) L (f x (F x)) (f x (G x))
    let k x := triplePartitionTest (A x ∪ C x) (R x) (B x ∪ E x) (T x) l h (j x)
      (tripleExtend (-(M:ℤ)) L (f x (H x)))
    let a := l + -(M:ℤ)
    let b := h + L
    (∃ ν : Ω → ℤ → ℝ, (∀ x ∈ s, (∀ i ∈ Icc a b, 0 ≤ ν x i) ∧
      (∑ i ∈ Icc a b, ν x i) = 1 ∧ ∀ i ∈ Ioc a b,
        (∑ z ∈ Icc i b, ν x z) ≤ trialAtRank (A x ∪ C x ∪ R x) (B x ∪ E x ∪ T x) i
          (fun X U => if k x i X U then 1 else 0)) ∧ ∀ i, μ i = ∑ x ∈ s, mass x * ν x i) →
    ∃ p : Ω → AdjacentRankCap,
      (∑ x ∈ s, mass x * nodeEval (O x) (F x ∪ G x ∪ H x) 3 (p x) (fun i => (i:ℝ))) =
        (∑ i ∈ Icc a b, (i:ℝ)*μ i) ∧
      ∀ t : ℝ, 1 ≤ t → (∑ x ∈ s, mass x * nodeEval (O x) (F x ∪ G x ∪ H x) 3 (p x) (fun i => |(i:ℝ)|^t)) ≤
        ∑ i ∈ Icc a b, μ i*|(i:ℝ)|^t := by
  intro l h O f j k a b hm
  have cap := node_design_law_cap s mass hmass σ τ I (fun x => F x ∪ G x ∪ H x)
    (fun x => A x ∪ C x ∪ R x) (fun x => B x ∪ E x ∪ T x) c K g L M q J h₀ δ ε P D k
    hb hrows hLM hMK hMg hI hO
  have hl : -(↑(3:ℕ):ℤ)*M = a := by unfold a l; omega
  have hh : (↑(3:ℕ):ℤ)*L = b := by unfold b h; omega
  specialize cap (by
    intro x hx
    obtain ⟨hin,hout,hfree,hfg,hgh,hac,hbe,har,hbt,ha,hc',hr,hb',he,ht,hsize⟩ := hvalid x hx
    simp only [disjoint_union_left] at hout
    have hd := Disjoint.mono_left hin hout.1.symm
    obtain ⟨hu,hv⟩ := disjoint_union_right.mp hfree
    obtain ⟨hf,hg⟩ := disjoint_union_right.mp (disjoint_union_left.mp hu).2
    have hh' := (disjoint_union_left.mp hv).2
    have of' := disjoint_union_left.mpr ⟨hout.1,hout.2.1.1⟩
    have og := disjoint_union_left.mpr ⟨hout.1,hout.2.1.2⟩
    have oh := disjoint_union_left.mpr ⟨hout.1,hout.2.2⟩
    have pf := node_trial_test _ _ _ _ hin of' hf c K L M h₀ δ ε P D hc hD (A x) (B x)
    have pg := node_trial_test _ _ _ _ hin og hg c K L M h₀ δ ε P D hc hD (C x) (E x)
    have ph := node_trial_test _ _ _ _ hin oh hh' c K L M h₀ δ ε P D hc hD (R x) (T x)
    have pj := triple_partition_rank _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
      hac hbe _ _ pf pg
    refine ⟨node_trial_triple _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hfree hgh
      (node_trial_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hu hfg
        (node_trial_single _ _ _ _ _ _ _ _ _ _ _ hin of' hf ha hb')
        (node_trial_single _ _ _ _ _ _ _ _ _ _ _ hin og hg hc' he))
      (node_trial_single _ _ _ _ _ _ _ _ _ _ _ hin oh hh' hr ht) ?_ ?_ pj ph,?_,?_,hsize⟩
    · rw [card_union_of_disjoint hac]; omega
    · rw [card_union_of_disjoint hgh] at hsize; omega
    · rw [card_union_of_disjoint har,card_union_of_disjoint hac]; omega
    · rw [card_union_of_disjoint hbt,card_union_of_disjoint hbe,card_union_of_disjoint hgh,
        card_union_of_disjoint hfg]; omega) μ
  dsimp only at cap
  rw [hl,hh] at cap
  exact cap hm

end Window.Pairs
