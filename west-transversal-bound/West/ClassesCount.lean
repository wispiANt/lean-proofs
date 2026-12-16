module

public import West.PartialBase
import West.Trace

/-! # Charging families of expensive components -/

@[expose] public section

namespace Papers.arxiv_2606_16921
open scoped _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph

namespace WestCharge
noncomputable section

variable {V : Type*} [Fintype V] {H : Hypergraph V} {f : Set V → ℝ}
    {x : V} {G : SimpleGraph V} {S : Finset (Finset V)}

def tr (K : Finset V) (e : Set V) := cost (e ∩ (K : Set V)).ncard

lemma high {V : Type*} [Finite V] {H : Hypergraph V} {f : Set V → ℝ}
    {K : Finset V} (hk : westIsHighComp H f K) :
    1 ≤ ∑ e ∈ edgeFinset H, tr K e * f e :=
  le_trans hk (penalty_trace_eq H f (K : Set V)).le

open Classical in
def hits (S : Finset (Finset V)) (e : Set V) :=
  S.filter (fun K : Finset V ↦ (e ∩ (K : Set V)).Nonempty)

open Classical in
def spent (H : Hypergraph V) (f : Set V → ℝ) (S : Finset (Finset V)) :=
  ∑ e ∈ edgeFinset H, (if (hits S e).Nonempty then cost e.ncard else 0) * f e

open Classical in
lemma disj (hs : S ⊆ westHighComps H f G) {K L : Finset V}
    (hk : K ∈ S) (hl : L ∈ S) (hne : K ≠ L) : Disjoint K L :=
  (G.gallaiEdmondsComps_props Finset.univ).2.2.1
    (Finset.mem_filter.mp (hs hk)).1 (Finset.mem_filter.mp (hs hl)).1 hne

lemma hits_le [Nonempty V] (hs : S ⊆ westHighComps H f G) (e : Set V) :
    (hits S e).card ≤ e.ncard := by
  classical
  have h : ∀ K ∈ hits S e, ∃ v, v ∈ e ∧ v ∈ K :=
    fun _ hk ↦ (Finset.mem_filter.mp hk).2
  choose! g hg using h
  rw [Set.ncard_eq_toFinset_card]
  refine Finset.card_le_card_of_injOn g (fun K hk ↦ ?_) ?_
  · exact (Set.Finite.mem_toFinset _).mpr (hg K hk).1
  · intro K hk L hl heq
    by_contra hne
    exact Finset.disjoint_left.mp (disj hs (Finset.mem_filter.mp hk).1
      (Finset.mem_filter.mp hl).1 hne) (hg K hk).2 (heq ▸ (hg L hl).2)

omit [Fintype V] in
lemma tr_le (K : Finset V) (e : Set V) : tr K e ≤ 1 := by
  unfold tr cost
  split_ifs <;> norm_num

omit [Fintype V] in
lemma tr_zero {K : Finset V} {e : Set V} (h : ¬ (e ∩ (K : Set V)).Nonempty) :
    tr K e = 0 := by simp [tr, Set.not_nonempty_iff_eq_empty.mp h, cost]

omit [Fintype V] in
lemma tr_sum (S : Finset (Finset V)) (e : Set V) :
    ∑ K ∈ S, tr K e = ∑ K ∈ hits S e, tr K e := by
  classical
  symm
  exact Finset.sum_subset (Finset.filter_subset _ _) fun _ hk h ↦
    tr_zero fun he ↦ h (Finset.mem_filter.mpr ⟨hk, he⟩)

open Classical in
lemma triple (hs : S ⊆ westHighComps H f G) (hg : initialShadowGraph H x ≤ G)
    {e : Set V} (he : e ∈ E(H)) (he3 : e.ncard = 3)
    {K : Finset V} (hk : K ∈ hits S e) :
    hits S e = {K} ∧ e ⊆ (K : Set V) ∪ (westCompNeighborsA G S : Set V) := by
  obtain ⟨hkS, v, hv, hvK⟩ := Finset.mem_filter.mp hk
  have sub : e ⊆ (K : Set V) ∪ (westCompNeighborsA G S : Set V) := by
    intro w hw
    by_cases hwK : w ∈ K
    · exact Or.inl hwK
    have hadj : G.Adj v w := hg (initialShadowGraph_adj_of_mem_threeShadow
      (mk_mem_threeShadow_iff.mpr ⟨fun h ↦ hwK (h ▸ hvK), e, he, he3, hv, hw⟩))
    have ha := (gallaiEdmonds_adj_mem_comp_or_A (Finset.mem_filter.mp (hs hkS)).1
      hvK (Finset.mem_univ w) hadj).resolve_left hwK
    exact Or.inr (Finset.mem_filter.mpr ⟨ha, K, hkS, v, hvK, hadj⟩)
  refine ⟨Finset.eq_singleton_iff_unique_mem.mpr ⟨hk, ?_⟩, sub⟩
  intro L hl
  obtain ⟨hlS, w, hw, hwL⟩ := Finset.mem_filter.mp hl
  by_contra hne
  rcases sub hw with hwK | hwA
  · exact Finset.disjoint_left.mp (disj hs hlS hkS hne) hwL hwK
  · exact Finset.disjoint_left.mp (G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ)
      (((G.gallaiEdmondsComps_props Finset.univ).1 L
        (Finset.mem_filter.mp (hs hlS)).1).2.1 hwL) (Finset.mem_filter.mp hwA).1

def block [DecidableEq V] (G : SimpleGraph V) (S : Finset (Finset V)) :=
  S.biUnion id ∪ westCompNeighborsA G S

open Classical in
lemma local_bound [DecidableEq V] (hs : S ⊆ westHighComps H f G)
    (hg : initialShadowGraph H x ≤ G) (hr : HasMaxRankLe H 3)
    {b c : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 2)
    (hc : ∀ e ∈ E(H), e.ncard ≤ 2 → 3 * ((hits S e).card : ℝ) + b ≤ c * (2 / 3))
    {e : Set V} (he : e ∈ E(H)) :
    3 * (∑ K ∈ S, tr K e) + b * tr (block G S) e ≤
      2 * ((e ∩ (westCompNeighborsA G S : Set V)).ncard : ℝ) +
        c * (if (hits S e).Nonempty then cost e.ncard else 0) := by
  rw [tr_sum]
  have hbt := mul_le_mul hb (tr_le (block G S) e) (cost_nonneg _) (by norm_num)
  by_cases h : (hits S e).Nonempty
  · simp only [h, ↓reduceIte]
    obtain ⟨K, hk⟩ := h
    have hpos := (Set.ncard_pos (Set.toFinite _)).mpr (show e.Nonempty from
      ((Finset.mem_filter.mp hk).2 : (e ∩ (K : Set V)).Nonempty).mono Set.inter_subset_left)
    by_cases h3 : e.ncard = 3
    · obtain ⟨heq, sub⟩ := triple hs hg he h3 hk
      have hsub : e ⊆ (block G S : Set V) := by
        intro v hv
        apply Finset.mem_union.mpr
        exact (sub hv).imp_left fun hvK ↦ Finset.mem_biUnion.mpr
          ⟨K, (Finset.mem_filter.mp hk).1, hvK⟩
      have hc3 : cost e.ncard = 0 := by norm_num [h3, cost]
      have hsize : 3 ≤ (e ∩ (K : Set V)).ncard +
          (e ∩ (westCompNeighborsA G S : Set V)).ncard := by
        rw [← h3]
        apply le_trans _ (Set.ncard_union_le _ _)
        apply Set.ncard_mono
        intro v hv
        exact (sub hv).imp (fun hv' ↦ ⟨hv, hv'⟩) (fun hv' ↦ ⟨hv, hv'⟩)
      rw [heq, Finset.sum_singleton, tr, tr, Set.inter_eq_self_of_subset_left hsub, hc3]
      unfold cost
      split_ifs with h1 h2
      · have hh : (2 : ℝ) ≤ (e ∩ (westCompNeighborsA G S : Set V)).ncard := by
          exact_mod_cast (by omega : 2 ≤ (e ∩ (westCompNeighborsA G S : Set V)).ncard)
        linarith
      · have hh : (1 : ℝ) ≤ (e ∩ (westCompNeighborsA G S : Set V)).ncard := by
          exact_mod_cast (by omega : 1 ≤ (e ∩ (westCompNeighborsA G S : Set V)).ncard)
        linarith
      · simp
    · have hle := (hr e he).2
      have hsum : (∑ K ∈ hits S e, tr K e) ≤ ((hits S e).card : ℝ) :=
        (Finset.sum_le_sum fun K _ ↦ tr_le K e).trans_eq (by simp)
      have hc' := hc e he (by omega)
      have ht := cost_nonneg (e ∩ (block G S : Set V)).ncard
      change 0 ≤ tr (block G S) e at ht
      have hcost : 2 / 3 ≤ cost e.ncard := by
        unfold cost
        split_ifs <;> norm_num; omega
      have hc0 : 0 ≤ c := by
        have h1 : (1 : ℝ) ≤ (hits S e).card := by
          exact_mod_cast Finset.card_pos.mpr (show (hits S e).Nonempty from ⟨K, hk⟩)
        linarith
      have hbt' := mul_le_mul_of_nonneg_left (tr_le (block G S) e) hb0
      linarith [mul_le_mul_of_nonneg_left hcost hc0,
        Nat.cast_nonneg (α := ℝ) (e ∩ (westCompNeighborsA G S : Set V)).ncard]
  · simp only [h, ↓reduceIte]
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty]
    by_cases ht : (e ∩ (block G S : Set V)).Nonempty
    · obtain ⟨v, hv, hvB⟩ := ht
      rcases Finset.mem_union.mp hvB with hvS | hvN
      · obtain ⟨K, hk, hvK⟩ := Finset.mem_biUnion.mp hvS
        exact (h ⟨K, Finset.mem_filter.mpr ⟨hk, v, hv, hvK⟩⟩).elim
      · have h1 : (1 : ℝ) ≤ (e ∩ (westCompNeighborsA G S : Set V)).ncard := by
          exact_mod_cast ((Set.ncard_pos (Set.toFinite _)).mpr
            (show (e ∩ (westCompNeighborsA G S : Set V)).Nonempty
            from ⟨v, hv, hvN⟩))
        linarith
    · rw [tr_zero ht]
      simp

lemma mass {V : Type*} [Finite V] {H : Hypergraph V} {f : Set V → ℝ}
    (hspan : IsSpanning H) (hf : IsExactFracEdgeCover H f) (N : Finset V) :
    (N.card : ℝ) = ∑ e ∈ edgeFinset H, ((e ∩ (N : Set V)).ncard : ℝ) * f e := by
  classical
  calc
    _ = ∑ v ∈ N, vertexCoverWeight H f v := by
      rw [Finset.sum_congr rfl fun v _ ↦ hf.2 v (hspan ▸ Set.mem_univ v)]
      simp
    _ = _ := by
      simp_rw [vertexCoverWeight_eq_sum_ite]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have h : e ∩ (N : Set V) = ↑(N.filter fun v ↦ v ∈ e) := by ext; simp [and_comm]
      rw [h, Set.ncard_coe_finset, ← Finset.sum_filter]
      simp

lemma charge [DecidableEq V] (hspan : IsSpanning H) (hr : HasMaxRankLe H 3)
    (hf : IsExactFracEdgeCover H f) (hg : initialShadowGraph H x ≤ G)
    (hs : S ⊆ westHighComps H f G) {b c : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 2)
    (hb' : b = 0 ∨ westIsHighComp H f (block G S))
    (hc : ∀ e ∈ E(H), e.ncard ≤ 2 → 3 * ((hits S e).card : ℝ) + b ≤ c * (2 / 3)) :
    3 * (S.card : ℝ) + b ≤ 2 * ((westCompNeighborsA G S).card : ℝ) + c * spent H f S := by
  classical
  have h1 : (S.card : ℝ) ≤ ∑ K ∈ S, ∑ e ∈ edgeFinset H, tr K e * f e := by
    exact le_trans (by simp : (S.card : ℝ) ≤ ∑ _ ∈ S, (1 : ℝ))
      (Finset.sum_le_sum fun K hk ↦ high (Finset.mem_filter.mp (hs hk)).2)
  have h2 : b ≤ b * ∑ e ∈ edgeFinset H, tr (block G S) e * f e := by
    rcases hb' with h | h
    · simp [h]
    · exact le_mul_of_one_le_right hb0 (high h)
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3)) h2).trans ?_
  rw [Finset.sum_comm, mass hspan hf]
  unfold spent
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he ↦ ?_
  have h := mem_edgeFinset.mp he
  have hh := mul_le_mul_of_nonneg_right (local_bound hs hg hr hb0 hb hc h) (hf.1 e h)
  simpa only [add_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum] using hh

lemma plain (hspan : IsSpanning H) (hr : HasMaxRankLe H 3)
    (hf : IsExactFracEdgeCover H f) (hg : initialShadowGraph H x ≤ G)
    (hs : S ⊆ westHighComps H f G) :
    3 * (S.card : ℝ) ≤ 2 * ((westCompNeighborsA G S).card : ℝ) + 9 * spent H f S := by
  classical
  let : Nonempty V := ⟨x⟩
  rw [← add_zero (3 * _)]
  refine charge hspan hr hf hg hs le_rfl (by norm_num) (Or.inl rfl) ?_
  intro e _ he
  have h : ((hits S e).card : ℝ) ≤ 2 := by exact_mod_cast (hits_le hs e).trans he
  linarith

end
end WestCharge

open WestCharge in
theorem west_count {V : Type*} [Fintype V] {H : Hypergraph V}
    (hspan : IsSpanning H) (hrank : HasMaxRankLe H 3)
    {f : Set V → ℝ} (hf_exact : IsExactFracEdgeCover H f)
    {x : V} {G : SimpleGraph V} (hG_ge : initialShadowGraph H x ≤ G)
    {S : Finset (Finset V)} (hS : S ⊆ westHighComps H f G) :
    3 * (S.card : ℝ) ≤ 2 * ((westCompNeighborsA G S).card : ℝ) + 9 * penalty H f := by
  classical
  refine (plain hspan hrank hf_exact hG_ge hS).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  refine Finset.sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_right ?_
    (hf_exact.1 e (mem_edgeFinset.mp he))
  split_ifs
  · exact le_rfl
  · exact cost_nonneg _

end Papers.arxiv_2606_16921
