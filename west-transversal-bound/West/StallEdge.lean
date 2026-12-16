module

public import West.PartialBase
public import West.Trace
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Papers.arxiv_2606_16921.Stall
open scoped _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] {H : Hypergraph V} {x : V} {G : SimpleGraph V}
abbrev Comps (G : SimpleGraph V) := G.gallaiEdmondsComps Finset.univ
abbrev cut (G : SimpleGraph V) := G.gallaiEdmondsA Finset.univ

structure Partial (H : Hypergraph V) (x : V) (G : SimpleGraph V) : Prop where
  rank : HasMaxRankLe H 3
  init : initialShadowGraph H x ≤ G
  stop : ∀ K ∈ Comps G, 3 ≤ K.card → x ∉ K → ∀ u ∈ K, ∀ w,
    {u,w} ∈ E(H) → w ∉ K → G.Adj u w

open Classical in
def small (x : V) (F : Finset (Finset V)) := F.filter fun K ↦ K.card = 1 ∧ x ∉ K
def big (F : Finset (Finset V)) := F.filter fun K ↦ K.card ≠ 1
open Classical in
def inc (e : Set V) (v : V) : ℝ := if (e.ncard = 1 ∨ e.ncard = 2) ∧ v ∈ e then 1 else 0
open Classical in
def price (x : V) (g : ℝ) (e : Set V) (K : Finset V) : ℝ :=
  if K.card = 1 then
    if (e ∩ (K : Set V)).Nonempty then
      if (e.ncard = 1 ∨ e.ncard = 2) ∧ x ∉ K then 4 - g else 4
    else 0
  else 3 * cost (e ∩ (K : Set V)).ncard

variable {F : Finset (Finset V)} {K J : Finset V} {e : Set V} {c d g : ℝ}

structure Rates (G : SimpleGraph V) (x : V) (F : Finset (Finset V)) (c d g : ℝ) : Prop where
  pos : 1 ≤ c
  base : 0 ≤ 2*c-d
  sm : 4-g ≤ 2*c
  smX : 2-g ≤ 2*c-d
  ls : ∀ K ∈ big F, x ∈ cut G → 1 ≤ 2*c-d
  xs : {x} ∈ F → 2 ≤ 2*c-d ∧ 4 ≤ 3*c-d
  xl : ∀ K ∈ big F, x ∈ K → 3 ≤ 2*c ∧ 2 ≤ 2*c-d ∧ 7-g ≤ 2*c
  ss : 2 ≤ (small x F).card → 8-2*g ≤ 2*c

open Classical in
lemma apart (hK : K ∈ Comps G) (hJ : J ∈ Comps G) (hne : K ≠ J) :
    Disjoint K J :=
  (G.gallaiEdmondsComps_props Finset.univ).2.2.1 hK hJ hne

open Classical in
lemma not_cut (hK : K ∈ Comps G) {v : V} (hv : v ∈ K) : v ∉ cut G :=
  Finset.disjoint_left.mp (G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ)
    (((G.gallaiEdmondsComps_props Finset.univ).1 K hK).2.1 hv)

lemma large_card (hK : K ∈ Comps G) (h : K.card ≠ 1) : 3 ≤ K.card := by
  obtain ⟨m, hm⟩ := (G.gallai_edmonds_structure Finset.univ).1 K hK
  omega

lemma pair_eq {W : Type*} [Finite W] {e : Set W} {u v : W} (hu : u ∈ e) (hv : v ∈ e)
    (hne : u ≠ v) (h : e.ncard ≤ 2) :
    ({u,v} : Set W) = e :=
  Set.eq_of_subset_of_ncard_le (Set.insert_subset hu (Set.singleton_subset_iff.mpr hv))
    (by rwa [Set.ncard_pair hne])

lemma confined (P : Partial H x G) (he : e ∈ E(H)) (hK : K ∈ Comps G)
    (hi : (e ∩ (K : Set V)).Nonempty)
    (hc : e.ncard = 3 ∨ x ∈ e ∨ (K.card ≠ 1 ∧ x ∉ K)) :
    e \ (K : Set V) ⊆ e ∩ (cut G : Set V) := by
  obtain ⟨u, hu, huK⟩ := hi
  rintro v ⟨hv, hvK⟩
  have hn : u ≠ v := fun h ↦ hvK (h ▸ huK)
  have ha : G.Adj u v := by
    by_cases h3 : e.ncard = 3
    · exact P.init (initialShadowGraph_adj_of_mem_threeShadow
        (mk_mem_threeShadow_iff.mpr ⟨hn, e, he, h3, hu, hv⟩))
    have h2 := (P.rank e he).2
    have heq := pair_eq hu hv hn (by omega)
    rw [← heq] at he
    rcases hc with h | h | h
    · contradiction
    · rw [← heq, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      exact P.init (initialShadowGraph_adj_iff.mpr
        ⟨hn, Or.inl ⟨he, h.imp Eq.symm Eq.symm⟩⟩)
    · exact P.stop K hK (large_card hK h.1) h.2 u huK v he hvK
  exact ⟨hv, (gallaiEdmonds_adj_mem_comp_or_A hK huK (Finset.mem_univ _) ha).resolve_left hvK⟩

lemma one_hit (P : Partial H x G) (he : e ∈ E(H)) (hF : F ⊆ Comps G)
    (R : Rates G x F c d g) (hK : K ∈ F) (hi : (e ∩ (K : Set V)).Nonempty) :
    price x g e K ≤ 2 * ((e ∩ (cut G : Set V)).ncard : ℝ) +
      3*c*cost e.ncard - d*inc e x := by
  classical
  have ha := Nat.cast_nonneg (α := ℝ) (e ∩ (cut G : Set V)).ncard
  have hn := Set.ncard_inter_add_ncard_sdiff_eq_ncard e (K : Set V)
  have hnr := congrArg (Nat.cast : ℕ → ℝ) hn
  push_cast at hnr
  have hm := (Set.ncard_pos (by toFinite_tac)).mpr hi
  have hc : e.ncard = 3 ∨ x ∈ e ∨ (K.card ≠ 1 ∧ x ∉ K) →
      ((e \ (K : Set V)).ncard : ℝ) ≤ (e ∩ (cut G : Set V)).ncard :=
    fun h ↦ by exact_mod_cast Set.ncard_le_ncard (confined P he (hF hK) hi h)
  have h1 : K.card = 1 → (e ∩ (K : Set V)).ncard = 1 := by
    intro h
    have := Set.ncard_le_ncard (Set.inter_subset_right (s := e) (t := (K : Set V)))
    rw [Set.ncard_coe_finset] at this
    omega
  have hk := (P.rank e he).2
  have hp := R.pos
  by_cases h3 : e.ncard = 3
  · specialize hc (Or.inl h3)
    have : (e ∩ (K : Set V)).ncard = 1 ∨ (e ∩ (K : Set V)).ncard = 2 ∨
        (e ∩ (K : Set V)).ncard = 3 := by omega
    rcases this with h|h|h <;> rw [h, h3] at hn <;>
      norm_num [price, inc, cost, hi, h, h3] <;>
      split_ifs <;> first | omega | (norm_num [h3,h] at hnr; linarith)
  have hs : e.ncard = 1 ∨ e.ncard = 2 := by omega
  by_cases hsmall : K.card = 1
  · rw [price, ite_eq_left hsmall, ite_eq_left hi]
    specialize h1 hsmall
    by_cases hx : x ∈ K
    · have heq : K = {x} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx)
        (by simp [hsmall])).symm
      have hxE : x ∈ e := by
        rw [heq] at hi
        simpa using hi
      obtain ⟨hb,hb'⟩ := R.xs (heq ▸ hK)
      specialize hc (Or.inr (Or.inl hxE))
      rcases hs with h|h <;> norm_num [inc,cost,h,hx,hxE] <;> norm_num [h,h1] at hnr <;> linarith
    · have hb := R.sm
      have hb' := R.smX
      by_cases hxE : x ∈ e
      · have ht := (Set.ncard_pos (by toFinite_tac)).mpr
          (show (e \ (K : Set V)).Nonempty from ⟨x,hxE,hx⟩)
        specialize hc (Or.inr (Or.inl hxE))
        have ht' : (1 : ℝ) ≤ (e \ (K : Set V)).ncard := by exact_mod_cast ht
        rcases hs with h|h <;> norm_num [inc,cost,h,hx,hxE] <;> linarith
      · rcases hs with h|h <;> norm_num [inc,cost,h,hx,hxE] <;> linarith
  rw [price, ite_eq_right hsmall]
  have hB : K ∈ big F := Finset.mem_filter.mpr ⟨hK,hsmall⟩
  have hb := R.ls K hB
  have hi2 : (e ∩ (K : Set V)).ncard = 1 ∨ (e ∩ (K : Set V)).ncard = 2 := by omega
  by_cases hx : x ∈ K
  · obtain ⟨hh,hh',_⟩ := R.xl K hB hx
    by_cases hxE : x ∈ e
    · specialize hc (Or.inr (Or.inl hxE))
      rcases hs with h|h <;> rcases hi2 with j|j <;>
        norm_num [inc,cost,h,j,hxE] <;> norm_num [h,j] at hnr <;> linarith
    · rcases hs with h|h <;> rcases hi2 with j|j <;>
        norm_num [inc,cost,h,j,hxE] <;> linarith
  · specialize hc (Or.inr (Or.inr ⟨hsmall,hx⟩))
    by_cases hxE : x ∈ e
    · specialize hb (confined P he (hF hK) hi (Or.inr (Or.inl hxE)) ⟨hxE,hx⟩).2
      have ht := (Set.ncard_pos (by toFinite_tac)).mpr
        (show (e \ (K : Set V)).Nonempty from ⟨x,hxE,hx⟩)
      have ht' : (1 : ℝ) ≤ (e \ (K : Set V)).ncard := by exact_mod_cast ht
      rcases hs with h|h <;> rcases hi2 with j|j <;>
        norm_num [inc,cost,h,j,hxE] <;> linarith
    · rcases hs with h|h <;> rcases hi2 with j|j <;>
        norm_num [inc,cost,h,j,hxE] <;> norm_num [h,j] at hnr <;> linarith

lemma cross (P : Partial H x G) (he : e ∈ E(H)) (hK : K ∈ Comps G)
    (hJ : J ∈ Comps G) (hne : K ≠ J)
    (hi : (e ∩ (K : Set V)).Nonempty) (hj : (e ∩ (J : Set V)).Nonempty) :
    e.ncard = 2 ∧ x ∉ e ∧ (K.card ≠ 1 → x ∈ K) ∧
    (e ∩ (K : Set V)).ncard = 1 := by
  obtain ⟨u,hu,huK⟩ := hi
  classical
  obtain ⟨v,hv,hvJ⟩ := hj
  have hvK := Finset.disjoint_right.mp (apart hK hJ hne) hvJ
  have hn : u ≠ v := fun h ↦ hvK (h ▸ huK)
  have hn' : ¬ (e.ncard = 3 ∨ x ∈ e ∨ (K.card ≠ 1 ∧ x ∉ K)) :=
    fun h ↦ not_cut hJ hvJ (confined P he hK ⟨u,hu,huK⟩ h ⟨hv,hvK⟩).2
  push Not at hn'
  have h2 := (P.rank e he).2
  have heq := pair_eq hu hv hn (by omega)
  have hcard : e.ncard = 2 := by rw [← heq,Set.ncard_pair hn]
  refine ⟨hcard,hn'.2.1,hn'.2.2,?_⟩
  have ha := (Set.ncard_pos (by toFinite_tac)).mpr
    (show (e ∩ (K : Set V)).Nonempty from ⟨u,hu,huK⟩)
  have hb := (Set.ncard_pos (by toFinite_tac)).mpr
    (show (e \ (K : Set V)).Nonempty from ⟨v,hv,hvK⟩)
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard e (K : Set V)
  omega

lemma total_price (P : Partial H x G) (he : e ∈ E(H)) (hF : F ⊆ Comps G)
    (R : Rates G x F c d g) :
    ∑ K ∈ F, price x g e K ≤ 2 * ((e ∩ (cut G : Set V)).ncard : ℝ) +
      3*c*cost e.ncard - d*inc e x := by
  classical
  let T := F.filter fun K : Finset V ↦ (e ∩ (K : Set V)).Nonempty
  have ha := Nat.cast_nonneg (α := ℝ) (e ∩ (cut G : Set V)).ncard
  rw [← Finset.sum_subset (show T ⊆ F from Finset.filter_subset _ _)
    (f := price x g e) (by
      intro K hK hn
      have hi : ¬ (e ∩ (K : Set V)).Nonempty := fun h ↦ hn (Finset.mem_filter.mpr ⟨hK,h⟩)
      simp [price,Set.not_nonempty_iff_eq_empty.mp hi,cost])]
  by_cases ht : T.Nonempty
  · obtain ⟨K,hK⟩ := ht
    obtain ⟨hk,hi⟩ := Finset.mem_filter.mp hK
    by_cases hs : ∃ J ∈ T, K ≠ J
    · obtain ⟨J,hJ,hn⟩ := hs
      obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hJ
      obtain ⟨hc,hx,hl,hnK⟩ := cross P he (hF hk) (hF hj) hn hi hj'
      obtain ⟨_,_,hl',hnJ⟩ := cross P he (hF hj) (hF hk) hn.symm hj' hi
      have heq : T = {K,J} := by
        obtain ⟨u,hu,huK⟩ := hi
        obtain ⟨v,hv,hvJ⟩ := hj'
        have huv : u ≠ v := fun h ↦ Finset.disjoint_left.mp (apart (hF hk) (hF hj) hn)
          huK (h.symm ▸ hvJ)
        have heq := pair_eq hu hv huv hc.le
        refine Finset.Subset.antisymm ?_
          (Finset.insert_subset hK (Finset.singleton_subset_iff.mpr hJ))
        intro L hL
        obtain ⟨hL',w,hw,hwL⟩ := Finset.mem_filter.mp hL
        rw [← heq,Set.mem_insert_iff,Set.mem_singleton_iff] at hw
        simp only [Finset.mem_insert,Finset.mem_singleton]
        by_contra! h
        rcases hw with rfl|rfl
        · exact Finset.disjoint_left.mp (apart (hF hL') (hF hk) h.1) hwL huK
        · exact Finset.disjoint_left.mp (apart (hF hL') (hF hj) h.2) hwL hvJ
      have hnot : ∀ L : Finset V, (e ∩ (L : Set V)).Nonempty → L.card = 1 → x ∉ L := by
        rintro L ⟨w,hw,hwL⟩ h1 hxL
        have hL : L = {x} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hxL)
          (by simp [h1])).symm
        have hwx : w = x := by simpa [hL] using hwL
        exact hx (hwx ▸ hw)
      rw [heq,Finset.sum_pair hn]
      by_cases hm : K.card = 1
      · by_cases hm' : J.card = 1
        · have hsub : ({K,J} : Finset _) ⊆ small x F := by
            simp [Finset.insert_subset_iff,small,hk,hj,hm,hm',hnot K hi hm,hnot J hj' hm']
          have hs2 := R.ss (by simpa [hn] using Finset.card_le_card hsub)
          norm_num [price,inc,cost,hc,hx,hm,hm',hi,hj',hnot K hi hm,hnot J hj' hm']
          linarith
        · have hxl := (R.xl J (Finset.mem_filter.mpr ⟨hj,hm'⟩) (hl' hm')).2.2
          norm_num [price,inc,cost,hc,hx,hm,hm',hi,hnot K hi hm,hnJ]
          linarith
      · have hxl := (R.xl K (Finset.mem_filter.mpr ⟨hk,hm⟩) (hl hm)).2.2
        have hm' : J.card = 1 := by
          by_contra h
          exact Finset.disjoint_left.mp (apart (hF hk) (hF hj) hn) (hl hm) (hl' h)
        norm_num [price,inc,cost,hc,hx,hm,hm',hj',hnot J hj' hm',hnK]
        linarith
    · push Not at hs
      rw [show T = {K} by
          ext J
          rw [Finset.mem_singleton]
          exact ⟨fun h ↦ (hs J h).symm,fun h ↦ h ▸ hK⟩,
        Finset.sum_singleton]
      exact one_hit P he hF R hk hi
  · rw [Finset.not_nonempty_iff_eq_empty.mp ht,Finset.sum_empty]
    have hp := R.pos
    have hb := R.base
    unfold inc cost
    split_ifs <;> (first | omega | norm_num) <;> linarith

end
end Papers.arxiv_2606_16921.Stall
