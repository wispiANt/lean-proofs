module

public import West.Repair
public import West.Reduction
import all West.Reduction

/-! # Extending the partial shadow at a minimal counterexample -/

public section

namespace Papers.arxiv_2606_16921

open scoped _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph

universe u

/-- The two structural conclusions suffice to prove the weighted local bound.
Maximality is taken among graphs reached by admissible additions, so the
ordered-edge hypothesis holds throughout the construction. -/
theorem weighted_local_of_step
    (deficiency : ∀ {V : Type u} [Fintype V] {H : Hypergraph V},
      IsMinimalWestCounterexample H → ∀ {f : Set V → ℝ}, IsExactFracEdgeCover H f →
      penalty H f < 1 → ∀ {x : V}, (∀ v, lowWeightAt H f v ≤ lowWeightAt H f x) →
      ∀ {G : SimpleGraph V}, initialShadowGraph H x ≤ G → G ≤ shadowGraph H →
      ¬ G.IsFactorCritical →
      (G.gallaiEdmondsA Finset.univ).card + 1 = (G.gallaiEdmondsComps Finset.univ).card)
    (crossing : ∀ {V : Type u} [Fintype V] {H : Hypergraph V},
      IsMinimalWestCounterexample H → ∀ {f : Set V → ℝ}, IsExactFracEdgeCover H f →
      penalty H f < 1 → ∀ {x : V}, (∀ v, lowWeightAt H f v ≤ lowWeightAt H f x) →
      ∀ {G : SimpleGraph V}, initialShadowGraph H x ≤ G → G ≤ shadowGraph H →
      ¬ G.IsFactorCritical →
      (G.gallaiEdmondsA Finset.univ).card + 1 = (G.gallaiEdmondsComps Finset.univ).card →
      1 ≤ (G.gallaiEdmondsA Finset.univ).card →
      ∃ u w : V, {u,w} ∈ E(H) ∧ ¬ G.Adj u w ∧
        ∃ K ∈ G.gallaiEdmondsComps Finset.univ,
          3 ≤ K.card ∧ x ∉ K ∧ ((u ∈ K ∧ w ∉ K) ∨ (w ∈ K ∧ u ∉ K))) :
    WeightedLocal.{u} := by
  classical
  intro V₀ _ H₀ hs hcov rank fc hf₀
  by_contra hn
  let P : ℕ → Prop := fun n ↦ ∃ (W : Type u) (_ : Finite W) (J : Hypergraph W),
    IsWestCounterexample J ∧ Nat.card W = n
  have hex : ∃ n, P n :=
    ⟨_, V₀, inferInstance, H₀, ⟨hs, hcov, rank, fc, hf₀, hn⟩, rfl⟩
  obtain ⟨V, hV, H, hc, heq⟩ := Nat.find_spec hex
  have hmin : IsMinimalWestCounterexample H :=
    ⟨hc, fun {W} _ J hj ↦ heq.trans_le (Nat.find_min' hex ⟨W, inferInstance, J, hj, rfl⟩)⟩
  let := Fintype.ofFinite V
  obtain ⟨f,hf,hp⟩ := hc.2.2.2.2.1
  have := hc.nonempty
  obtain ⟨x, -, hmax⟩ := Finset.exists_max_image Finset.univ (lowWeightAt H f)
    Finset.univ_nonempty
  have hx (v : V) := hmax v (Finset.mem_univ _)
  let S : Set (SimpleGraph V) := {G | Reach H x G}
  obtain ⟨G, hr, htop⟩ := S.toFinite.exists_maximal ⟨_, Reach.initial⟩
  change Reach H x G at hr
  obtain ⟨hge, hle⟩ := Repair.bounds hr
  have hnfc : ¬ G.IsFactorCritical := fun h ↦ hc.2.2.2.2.2 (saving_of_reach hc.one_lt hr h)
  have hd := deficiency hmin hf hp hx hge hle hnfc
  have ha := west_A_pos hc hf hp hx hr hnfc hd
  obtain ⟨u,w,he,hu,K,hk,hsize,hnx,hcross⟩ := crossing hmin hf hp hx hge hle hnfc hd ha
  let G' := G ⊔ SimpleGraph.fromEdgeSet {s(u,w)}
  have hr' : Reach H x G' := hr.step
    ⟨⟨hd,ha⟩,u,w,he,hu,rfl,K,hk,hsize,hnx,hcross⟩
  have hne : u ≠ w := by rintro rfl; tauto
  apply hu
  apply (show G' ≤ G from htop hr' le_sup_left)
  apply Or.inr
  rw [SimpleGraph.fromEdgeSet_adj]
  exact ⟨rfl, hne⟩

end Papers.arxiv_2606_16921
