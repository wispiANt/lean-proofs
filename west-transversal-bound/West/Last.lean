module

public import West.Expose
public import West.PreConfig
public import West.Residual
public import West.SyntheticMass

/-! # Excluding the final two-singleton configuration -/

public section
namespace Papers.arxiv_2606_16921

open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph

open Classical in
/-- The two triples cover the deleted vertices. Every residual component is therefore
expensive, and the refined inequality supplies a saving by pair substitution. -/
theorem west_last {V : Type*} [Fintype V] [DecidableEq V] {H : Hypergraph V}
    (hmin : IsMinimalWestCounterexample H) {f : Set V → ℝ} (hf : IsExactFracEdgeCover H f)
    (hp : penalty H f < 1) {x : V} (hx : ∀ v, lowWeightAt H f v ≤ lowWeightAt H f x)
    {G : SimpleGraph V} (hg : initialShadowGraph H x ≤ G) (hle : G ≤ shadowGraph H)
    (hd : (G.gallaiEdmondsA Finset.univ).card + 1 = (G.gallaiEdmondsComps Finset.univ).card)
    {y z a b : V} (hyz : y ≠ z) (hxy : x ≠ y) (hxz : x ≠ z)
    (hy : {y} ∈ G.gallaiEdmondsComps Finset.univ)
    (hz : {z} ∈ G.gallaiEdmondsComps Finset.univ)
    (hab : a ≠ b) (hA : G.gallaiEdmondsA Finset.univ = {a,b})
    (hb : lowWeightAt H f x < 1)
    (href : ∀ (_ : SyntheticPreConfig H y z a b) (R : Finset V),
      (shadowGraph H).maxMatchedOn R + 1 = R.card →
      (∀ v ∈ (shadowGraph H).gallaiEdmondsD R,
        ¬ (shadowGraph H).Adj v y ∧ ¬ (shadowGraph H).Adj v z) →
      (∀ v, v ∉ R → v = y ∨ v = z ∨ v = a ∨ v = b) → y ∉ R → z ∉ R →
      (∀ K ∈ (shadowGraph H).gallaiEdmondsComps R, westIsHighComp H f K) →
      2 * synT H f y z + (if {y,z} ∈ H.edgeSet then f {y,z} else 0) +
        synJ H f y z a b + 2 * synF H f y z a b + 3 / 2 * synS H f y z < 2) :
    False := by
  classical
  have hs := hmin.1.1
  have hr := hmin.1.2.2.1
  obtain ⟨c, hj⟩ := west_preconfig hs hr hf hx hg hyz hxy hxz hy hz hab hA hb
  let R := Finset.univ \ {y,z,a,b}
  have hcard : R.card + 4 = Nat.card V := west_residual_card hyz hy hz hA hab
  have hres : (shadowGraph H).maxMatchedOn R + 1 = R.card :=
    west_residual hle hyz hy hz hA hab hd
  have hsep := west_residual_sep hle hyz hy hz hA hab hd hmin.1 c.hy c.hz
  have hout : ∀ v, v ∉ R → v = y ∨ v = z ∨ v = a ∨ v = b := by
    intro v hv
    by_contra hn
    exact hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa using hn⟩)
  apply hmin.1.2.2.2.2.2
  refine synthetic_of_refined hs hf hr hp hmin.1.odd_natCard c hx hxy hxz hj
    (href c R hres hsep hout (by simp [R]) (by simp [R]) ?_) hmin.smaller
  intro K hK
  have hleK : K.card ≤ R.card := Finset.card_le_card
    ((((shadowGraph H).gallaiEdmondsComps_props R).1 K hK).2.1.trans
      ((shadowGraph H).gallaiEdmondsD_subset R))
  let B : Finset (Set V) := {{y,a,b}, {z,a,b}}
  refine west_expensive hmin hf le_rfl hres hK (by omega) (B := B) ?_ ?_ ?_
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact c.hy
    · rw [Finset.mem_singleton.mp he]
      exact c.hz
  · intro v hv
    rcases hout v hv with h | h | h | h <;> subst v
    · exact ⟨_, Finset.mem_insert_self _ _, by simp⟩
    · exact ⟨{z,a,b}, by simp [B], by simp⟩
    · exact ⟨_, Finset.mem_insert_self _ _, by simp⟩
    · exact ⟨_, Finset.mem_insert_self _ _, by simp⟩
  · have hB : B.card ≤ 2 := Finset.card_le_two
    omega

end Papers.arxiv_2606_16921
