module

public import West.ClassesCount
import Mathlib.Combinatorics.Hall.Finite

/-! # Deficiency two via a smallest Hall obstruction -/

public section
namespace Papers.arxiv_2606_16921
open scoped _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph

namespace WestCharge
variable {V : Type*} [Fintype V] [DecidableEq V] {H : Hypergraph V} {f : Set V → ℝ}
    {x : V} {G : SimpleGraph V} {S T U : Finset (Finset V)}

omit [DecidableEq V] in
private lemma mono (G : SimpleGraph V) (h : T ⊆ S) :
    westCompNeighborsA G T ⊆ westCompNeighborsA G S := by
  classical
  intro a ha
  obtain ⟨haA, K, hk, hadj⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨haA, K, h hk, hadj⟩

omit [DecidableEq V] in
private lemma hall (h : T ⊆ S) (ht : T.card = (westCompNeighborsA G S).card)
    (hh : ∀ U ⊆ T, U.card ≤ (westCompNeighborsA G U).card) :
    ∃ φ : (westCompNeighborsA G S) ≃ T, ∀ a, ∃ v ∈ (φ a).1, G.Adj v a.1 := by
  classical
  let F : T → Finset V := fun K ↦ westCompNeighborsA G {K.val}
  have hF : ∀ W : Finset T, W.card ≤ (W.biUnion F).card := by
    intro W
    rw [← Finset.card_image_of_injective W Subtype.val_injective]
    refine (hh _ (fun _ hk ↦ ?_)).trans (Finset.card_le_card ?_)
    · obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hk
      exact K.property
    · intro a ha
      obtain ⟨haA, K, hk, hadj⟩ := Finset.mem_filter.mp ha
      obtain ⟨L, hl, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_biUnion.mpr ⟨L, hl,
        Finset.mem_filter.mpr ⟨haA, L.val, Finset.mem_singleton_self _, hadj⟩⟩
  obtain ⟨g, hgi, hgm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' F).mp hF
  let g' : T → westCompNeighborsA G S := fun K ↦
    ⟨g K, mono G (Finset.singleton_subset_iff.mpr (h K.property)) (hgm K)⟩
  have hbij : Function.Bijective g' := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun _ _ heq ↦ hgi (congrArg Subtype.val heq), by simpa⟩
  let q := Equiv.ofBijective g' hbij
  refine ⟨q.symm, fun a ↦ ?_⟩
  obtain ⟨_, K, hk, hadj⟩ := Finset.mem_filter.mp (hgm (q.symm a))
  rw [Finset.mem_singleton.mp hk, show g (q.symm a) = a.val from
    congrArg Subtype.val (q.apply_symm_apply a)] at hadj
  exact hadj

private def Separated (H : Hypergraph V) (G : SimpleGraph V) (S : Finset (Finset V)) :=
    ∀ K ∈ S, ∀ L ∈ S, K ≠ L → ∀ φ : (westCompNeighborsA G S) ≃ ((S.erase K).erase L),
      (∀ a, ∃ v ∈ (φ a).1, G.Adj v a.1) → ∀ v ∈ K, ∀ w ∈ L, ¬ (shadowGraph H).Adj v w

private lemma witness (hr : HasMaxRankLe H 3) (hs : S ⊆ westHighComps H f G)
    (hc : S.card = (westCompNeighborsA G S).card + 2) (hsep : Separated H G S)
    {e : Set V} (he : e ∈ E(H)) {K L : Finset V}
    (hK : K ∈ hits S e) (hL : L ∈ hits S e) (hne : K ≠ L) :
    ∃ U ⊆ S, K ∉ U ∧ L ∉ U ∧ (westCompNeighborsA G U).card < U.card := by
  classical
  obtain ⟨hk, v, hv, hvK⟩ := Finset.mem_filter.mp hK
  obtain ⟨hl, w, hw, hwL⟩ := Finset.mem_filter.mp hL
  by_contra! h
  have sub : (S.erase K).erase L ⊆ S :=
    (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have ht : ((S.erase K).erase L).card = (westCompNeighborsA G S).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hl⟩),
      Finset.card_erase_of_mem hk, hc]
    omega
  obtain ⟨φ, hφ⟩ := hall sub ht fun U hu ↦ h U (hu.trans sub)
    (fun hk' ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hu hk')).2).1 rfl)
    (fun hl' ↦ (Finset.mem_erase.mp (hu hl')).1 rfl)
  apply hsep K hk L hl hne φ hφ v hvK w hwL
  exact (shadowGraph_adj_iff_exists_mem hr).mpr
    ⟨fun heq ↦ Finset.disjoint_left.mp (disj hs hk hl hne) hvK (heq ▸ hwL), e, he, hv, hw⟩

private lemma submod (G : SimpleGraph V) (T U : Finset (Finset V)) :
    (westCompNeighborsA G (T ∪ U)).card + (westCompNeighborsA G (T ∩ U)).card ≤
      (westCompNeighborsA G T).card + (westCompNeighborsA G U).card := by
  classical
  rw [← Finset.card_union_add_card_inter (westCompNeighborsA G T) (westCompNeighborsA G U)]
  apply Nat.add_le_add <;> apply Finset.card_le_card
  · intro a ha
    obtain ⟨haA, K, hk, hadj⟩ := Finset.mem_filter.mp ha
    rcases Finset.mem_union.mp hk with hk | hk
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haA, K, hk, hadj⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haA, K, hk, hadj⟩)
  · exact Finset.subset_inter (mono G Finset.inter_subset_left) (mono G Finset.inter_subset_right)

omit [DecidableEq V] in
private lemma single (hspan : IsSpanning H) (hr : HasMaxRankLe H 3)
    (hf : IsExactFracEdgeCover H f) (hg : initialShadowGraph H x ≤ G)
    (hs : S ⊆ westHighComps H f G)
    (h : ∀ e ∈ E(H), (hits S e).card ≤ 1) :
    6 * (S.card : ℝ) ≤ 4 * ((westCompNeighborsA G S).card : ℝ) + 9 * spent H f S := by
  classical
  have h' := charge hspan hr hf hg hs (b := 0) (c := 9 / 2) le_rfl (by norm_num) (Or.inl rfl)
  have hh : ∀ e ∈ E(H), e.ncard ≤ 2 → 3 * ((hits S e).card : ℝ) + 0 ≤ (9 / 2) * (2 / 3) := by
    intro e he _
    have h1 : ((hits S e).card : ℝ) ≤ 1 := by exact_mod_cast h e he
    linarith
  linarith [h' hh]

private lemma combined (hspan : IsSpanning H) (hr : HasMaxRankLe H 3)
    (hf : IsExactFracEdgeCover H f) (hg : initialShadowGraph H x ≤ G)
    (hs : S ⊆ westHighComps H f G) (hb : westIsHighComp H f (block G S)) :
    3 * (S.card : ℝ) + 2 ≤ 2 * ((westCompNeighborsA G S).card : ℝ) + 12 * spent H f S := by
  let : Nonempty V := ⟨x⟩
  refine charge hspan hr hf hg hs (by norm_num) le_rfl (Or.inr hb) ?_
  intro e _ he
  have h : ((hits S e).card : ℝ) ≤ 2 := by exact_mod_cast (hits_le hs e).trans he
  linarith

omit [DecidableEq V] in
private lemma spent_add (hf : IsExactFracEdgeCover H f)
    (h : ∀ e ∈ E(H), (hits T e).Nonempty → ¬ (hits U e).Nonempty) :
    spent H f T + spent H f U ≤ penalty H f := by
  classical
  unfold spent penalty
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he ↦ ?_
  have he' := mem_edgeFinset.mp he
  have h0 := mul_nonneg (cost_nonneg e.ncard) (hf.1 e he')
  split_ifs with ht hu
  · exact (h e he' ht hu).elim
  · simp
  · simp
  · simpa using h0

private lemma split_spent (hf : IsExactFracEdgeCover H f)
    (hr : HasMaxRankLe H 3) (hs : S ⊆ westHighComps H f G)
    (hc : S.card = (westCompNeighborsA G S).card + 2) (hsep : Separated H G S)
    (hminS : ∀ U ⊂ S, U.card ≤ (westCompNeighborsA G U).card + 1)
    (ht : T ⊆ S) (hd : (westCompNeighborsA G T).card < T.card)
    (hmin : ∀ U ⊆ S, (westCompNeighborsA G U).card < U.card → T.card ≤ U.card) :
    spent H f T + spent H f (S \ T) ≤ penalty H f := by
  classical
  refine spent_add hf ?_
  rintro e he ⟨K, hK⟩ ⟨L, hL⟩
  obtain ⟨hk, hk'⟩ := Finset.mem_filter.mp hK
  obtain ⟨hl, hl'⟩ := Finset.mem_filter.mp hL
  obtain ⟨hlS, hlT⟩ := Finset.mem_sdiff.mp hl
  obtain ⟨U, hu, hku, hlu, hud⟩ := witness hr hs hc hsep he
    (K := K) (L := L) (Finset.mem_filter.mpr ⟨ht hk, hk'⟩)
    (Finset.mem_filter.mpr ⟨hlS, hl'⟩) (fun heq ↦ hlT (heq ▸ hk))
  have h1 := hminS (T ∪ U) ((Finset.ssubset_iff_of_subset (Finset.union_subset ht hu)).mpr
    ⟨L, hlS, fun h ↦ (Finset.mem_union.mp h).elim hlT hlu⟩)
  have h2 : (T ∩ U).card < T.card :=
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset Finset.inter_subset_left).mpr
      ⟨K, hk, fun h ↦ hku (Finset.mem_inter.mp h).2⟩)
  have h3 := hmin (T ∩ U) (Finset.inter_subset_left.trans ht)
  have h4 := submod G T U
  have h5 := Finset.card_union_add_card_inter T U
  omega

private lemma obstruction (hr : HasMaxRankLe H 3) (hs : S ⊆ westHighComps H f G)
    (hc : S.card = (westCompNeighborsA G S).card + 2) (hsep : Separated H G S)
    (ht : T ⊆ S) (h : ¬ ∀ e ∈ E(H), (hits T e).card ≤ 1) :
    ∃ U ⊆ S, (westCompNeighborsA G U).card < U.card ∧ U.card + 2 ≤ S.card ∧
      (T.card ≤ 2 → U ⊆ S \ T) := by
  classical
  push Not at h
  obtain ⟨e, he, hh⟩ := h
  obtain ⟨K, hK, L, hL, hne⟩ := Finset.one_lt_card.mp hh
  obtain ⟨hk, hk'⟩ := Finset.mem_filter.mp hK
  obtain ⟨hl, hl'⟩ := Finset.mem_filter.mp hL
  obtain ⟨U, hu, hku, hlu, hud⟩ := witness hr hs hc hsep he
    (K := K) (L := L) (Finset.mem_filter.mpr ⟨ht hk, hk'⟩)
    (Finset.mem_filter.mpr ⟨ht hl, hl'⟩) hne
  have sub : ({K, L} : Finset (Finset V)) ⊆ T :=
    Finset.insert_subset hk (Finset.singleton_subset_iff.mpr hl)
  have hsub : U ⊆ S \ {K, L} := by
    intro J hj
    exact Finset.mem_sdiff.mpr ⟨hu hj, by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl) <;> contradiction⟩
  refine ⟨U, hu, hud, ?_, ?_⟩
  · have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_le_card (sub.trans ht)
    rw [Finset.card_sdiff_of_subset (sub.trans ht), Finset.card_pair hne] at h1
    rw [Finset.card_pair hne] at h2
    omega
  · intro h2
    rwa [← Finset.eq_of_subset_of_card_le sub (by rwa [Finset.card_pair hne])]

omit [DecidableEq V] in
private lemma small (G : SimpleGraph V) (hc : S.card = (westCompNeighborsA G S).card + 2)
    (h : ∃ U ⊆ S, (westCompNeighborsA G U).card < U.card ∧ U.card + 2 ≤ S.card) :
    ∃ T ⊆ S, (westCompNeighborsA G T).card < T.card ∧ T.card + 2 ≤ S.card ∧
      ∀ U ⊆ S, (westCompNeighborsA G U).card < U.card → T.card ≤ U.card := by
  classical
  classical
  let F := S.powerset.filter fun U ↦ (westCompNeighborsA G U).card < U.card
  have hF : F.Nonempty := ⟨S, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), by omega⟩⟩
  obtain ⟨T, ht, hmin⟩ := Finset.exists_min_image F Finset.card hF
  obtain ⟨htS, hd⟩ := Finset.mem_filter.mp ht
  have hm : ∀ U ⊆ S, (westCompNeighborsA G U).card < U.card → T.card ≤ U.card :=
    fun U hu hud ↦ hmin U (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hu, hud⟩)
  obtain ⟨U, hu, hud, hu2⟩ := h
  exact ⟨T, Finset.mem_powerset.mp htS, hd, by have := hm U hu hud; omega, hm⟩

end WestCharge

open WestCharge in
theorem west_classes {V : Type*} [Fintype V] [DecidableEq V] {H : Hypergraph V}
    (hspan : IsSpanning H) (hrank : HasMaxRankLe H 3)
    {f : Set V → ℝ} (hf_exact : IsExactFracEdgeCover H f)
    {x : V} {G : SimpleGraph V} (hG_ge : initialShadowGraph H x ≤ G)
    {S : Finset (Finset V)} (hS : S ⊆ westHighComps H f G)
    (hcard : S.card = (westCompNeighborsA G S).card + 2) (hS4 : S.card ≤ 4)
    (hminS : ∀ T ⊂ S, T.card ≤ (westCompNeighborsA G T).card + 1)
    (hsep : ∀ K ∈ S, ∀ L ∈ S, K ≠ L → ∀ φ : (westCompNeighborsA G S) ≃ ((S.erase K).erase L),
      (∀ a, ∃ v ∈ (φ a).1, G.Adj v a.1) → ∀ v ∈ K, ∀ w ∈ L, ¬ (shadowGraph H).Adj v w)
    (hblock : S.card = 4 → ∀ T ⊆ S, T.card = 2 → (westCompNeighborsA G T).card = 1 →
      (westCompNeighborsA G (S \ T)).card = 1 →
      westIsHighComp H f (T.biUnion id ∪ westCompNeighborsA G T)) :
    1 ≤ penalty H f := by
  classical
  have hcard' : (S.card : ℝ) = (westCompNeighborsA G S).card + (2 : ℝ) := by
    exact_mod_cast hcard
  by_cases hall : ∀ e ∈ E(H), (hits S e).card ≤ 1
  · have h1 := single hspan hrank hf_exact hG_ge hS hall
    have h2 : spent H f S ≤ penalty H f := by
      refine Finset.sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_right ?_
        (hf_exact.1 e (mem_edgeFinset.mp he))
      split_ifs
      · exact le_rfl
      · exact cost_nonneg _
    linarith [Nat.cast_nonneg (α := ℝ) (westCompNeighborsA G S).card]
  obtain ⟨U, hu, hd, hsize, _⟩ := obstruction hrank hS hcard hsep (Finset.Subset.refl S) hall
  obtain ⟨T, ht, htd, ht2, hm⟩ := small G hcard ⟨U, hu, hd, hsize⟩
  have hspent := split_spent hf_exact hrank hS hcard hsep hminS ht htd hm
  have hsub : S \ T ⊆ S := Finset.sdiff_subset
  have hdiff := Finset.card_sdiff_of_subset ht
  by_cases hthin : ∀ e ∈ E(H), (hits T e).card ≤ 1
  · have h1 := single hspan hrank hf_exact hG_ge (ht.trans hS) hthin
    have h2 := plain hspan hrank hf_exact hG_ge (hsub.trans hS)
    have h3 := Finset.card_le_card (WestCharge.mono G hsub)
    have h4 : 9 + 4 * (westCompNeighborsA G T).card + 2 * (westCompNeighborsA G (S \ T)).card ≤
        6 * T.card + 3 * (S \ T).card := by omega
    have h5 : 9 + 4 * ((westCompNeighborsA G T).card : ℝ) +
        2 * (westCompNeighborsA G (S \ T)).card ≤
        6 * (T.card : ℝ) + 3 * (S \ T).card := by exact_mod_cast h4
    linarith
  -- Both sides must be pairs with one private neighbor each.
  obtain ⟨W, hw, hwd, _, hw'⟩ := obstruction hrank hS hcard hsep ht hthin
  have htcard : T.card = 2 := by
    by_contra hn
    apply hthin
    intro e _
    have hh : hits T e ⊆ T := Finset.filter_subset _ _
    have := Finset.card_le_card hh
    omega
  have hs4 : S.card = 4 := by omega
  have hdcard : (S \ T).card = 2 := by omega
  have hwcard := hm W hw hwd
  have hweq := Finset.eq_of_subset_of_card_le (hw' (by omega)) (by omega)
  subst W
  have htmin := hminS T ⟨ht, fun h ↦ by have := Finset.card_le_card h; omega⟩
  have hdmin := hminS (S \ T) ⟨hsub, fun h ↦ by have := Finset.card_le_card h; omega⟩
  have hnt : (westCompNeighborsA G T).card = 1 := by omega
  have hnd : (westCompNeighborsA G (S \ T)).card = 1 := by omega
  have h1 := combined hspan hrank hf_exact hG_ge (ht.trans hS)
    (hblock hs4 T ht htcard hnt hnd)
  have h2 := combined hspan hrank hf_exact hG_ge (hsub.trans hS)
    (hblock hs4 _ hsub hdcard hnd (by rwa [Finset.sdiff_sdiff_eq_self ht]))
  rw [htcard, hnt] at h1
  rw [hdcard, hnd] at h2
  norm_num at h1 h2
  linarith

end Papers.arxiv_2606_16921
