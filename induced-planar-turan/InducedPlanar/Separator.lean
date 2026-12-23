module

public import InducedPlanar.Contraction
public import Papers.arxiv_2604_25829.ConjecturesP6

@[expose] public section

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Hilal Hama Karim, "Induced
   planar Turán numbers", arXiv:2604.25829, https://arxiv.org/abs/2604.25829. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Adapted from Google DeepMind formal-papers-2026, arxiv/2604.25829
   (704d409), EdgeAmalgam.lean and P5Main.lean, Apache-2.0.
   We strengthen the branch model to an induced minor, count a shared
   edge in both pieces and replace the P5-specific induction. -/

open SimpleGraph Papers.arxiv_2604_25829

namespace PlanarTuran

variable {V : Type*}
private lemma walk_induce_to_insert {G : SimpleGraph V} {X : Set V} {x : V}
    {H : (G.induce Xᶜ).ConnectedComponent} :
    ∀ {a b : ↥Xᶜ}, (G.induce Xᶜ).Walk a b →
      (G.induce Xᶜ).connectedComponentMk b = H →
      (ha : a.1 ∈ insert x {v : V | ∃ hv : v ∈ Xᶜ,
        (G.induce Xᶜ).connectedComponentMk ⟨v, hv⟩ = H}) →
      (hb : b.1 ∈ insert x {v : V | ∃ hv : v ∈ Xᶜ,
        (G.induce Xᶜ).connectedComponentMk ⟨v, hv⟩ = H}) →
      (G.induce (insert x {v : V | ∃ hv : v ∈ Xᶜ,
        (G.induce Xᶜ).connectedComponentMk ⟨v, hv⟩ = H})).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩
  | _, _, .nil, _, _, _ => Reachable.refl _
  | a, b, .cons hab q, hbH, ha, hb => by
    rename_i c
    have hcH : (G.induce Xᶜ).connectedComponentMk c = H :=
      (ConnectedComponent.sound q.reachable).trans hbH
    have hc_mem : c.1 ∈ insert x {v : V | ∃ hv : v ∈ Xᶜ,
        (G.induce Xᶜ).connectedComponentMk ⟨v, hv⟩ = H} := Or.inr ⟨c.2, hcH⟩
    have hstep : (G.induce _).Adj ⟨a.1, ha⟩ ⟨c.1, hc_mem⟩ := induce_adj.mpr (induce_adj.mp hab)
    exact hstep.reachable.trans (walk_induce_to_insert q hbH hc_mem hb)

private lemma side_model
    {G : SimpleGraph V} (hconn : G.IsVertexConnected 2)
    {x y : V} (hxy : x ≠ y) (hnc : ¬ (G.induce ({x, y} : Set V)ᶜ).Connected)
    {S : Set V} (H : (G.induce ({x, y} : Set V)ᶜ).ConnectedComponent)
    (hdisjS : ∀ v ∈ S, ∀ hv : v ∈ ({x, y} : Set V)ᶜ,
      (G.induce ({x, y} : Set V)ᶜ).connectedComponentMk ⟨v, hv⟩ ≠ H) :
    ∃ B, Model G ((addCliqueOn G {x, y}).induce S) B := by
  classical
  let X : Set V := {x, y}
  have hX : X.ncard = 2 := Set.ncard_pair hxy
  let CH : Set V := {v : V | ∃ hv : v ∈ Xᶜ, (G.induce Xᶜ).connectedComponentMk ⟨v, hv⟩ = H}
  obtain ⟨wx, hwxH, hwx_adj⟩ :=
    obs1_cut_mem_exists_adj_component hconn (by decide) hX hnc H (by simp [X] : x ∈ X)
  obtain ⟨wy, hwyH, hwy_adj⟩ :=
    obs1_cut_mem_exists_adj_component hconn (by decide) hX hnc H (by simp [X] : y ∈ X)
  let B : ↥S → Set V := fun u ↦ if u.1 = x then insert x CH else {u.1}
  refine ⟨B, fun u ↦ ?_, fun u ↦ ?_, fun u v hne ↦ ?_, fun {u v} hadj ↦ ?_, ?_⟩
  · by_cases hux : u.1 = x
    · have hBu : B u = insert x CH := by simp only [B, hux, ↓reduceIte]
      rw [hBu]; exact ⟨x, Set.mem_insert x CH⟩
    · have hBu : B u = {u.1} := by simp only [B, hux, ↓reduceIte]
      rw [hBu]; exact ⟨u.1, rfl⟩
  · by_cases hux : u.1 = x
    · have hBu : B u = insert x CH := by simp only [B, hux, ↓reduceIte]
      rw [hBu, connected_iff]
      refine ⟨?_, ⟨⟨x, Set.mem_insert x CH⟩⟩⟩
      have hto_x : ∀ z : ↥(insert x CH),
          (G.induce (insert x CH)).Reachable z ⟨x, Set.mem_insert x CH⟩ := by
        rintro ⟨z, rfl | ⟨hzc, hzH⟩⟩
        · exact Reachable.refl _
        · obtain ⟨p⟩ := ConnectedComponent.exact (hzH.trans hwxH.symm)
          have hreach := walk_induce_to_insert (x := x) p hwxH
            (Or.inr ⟨hzc, hzH⟩) (Or.inr ⟨wx.2, hwxH⟩)
          have hstep : (G.induce (insert x CH)).Adj
              ⟨wx.1, Or.inr ⟨wx.2, hwxH⟩⟩ ⟨x, Set.mem_insert x CH⟩ :=
            induce_adj.mpr hwx_adj.symm
          exact hreach.trans hstep.reachable
      exact fun a b ↦ (hto_x a).trans (hto_x b).symm
    · have hBu : B u = {u.1} := by simp only [B, hux, ↓reduceIte]
      rw [hBu, connected_iff]
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨u.1, rfl⟩⟩⟩
      rw [Set.mem_singleton_iff] at ha hb
      subst ha; subst hb; exact Reachable.refl _
  · dsimp only [B]
    have huv : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr hne
    rw [Set.disjoint_left]
    intro z hzu hzv
    split_ifs at hzu hzv with hux hvx
    · exact huv (hux.trans hvx.symm)
    · rw [Set.mem_singleton_iff] at hzv; subst hzv
      rcases hzu with rfl | ⟨hvc, hvH⟩
      · exact hvx rfl
      · exact hdisjS v.1 v.2 hvc hvH
    · rw [Set.mem_singleton_iff] at hzu; subst hzu
      rcases hzv with rfl | ⟨huc, huH⟩
      · exact hux rfl
      · exact hdisjS u.1 u.2 huc huH
    · exact huv ((Set.mem_singleton_iff.mp hzu).symm.trans (Set.mem_singleton_iff.mp hzv))
  · have hmem_self : ∀ w : ↥S, w.1 ∈ B w := fun w ↦ by
      dsimp only [B]
      split_ifs with hwx
      · exact hwx ▸ Set.mem_insert x CH
      · exact rfl
    rcases addCliqueOn_adj.mp (induce_adj.mp hadj) with hG | ⟨huv_ne, huX, hvX⟩
    · exact ⟨u.1, hmem_self u, v.1, hmem_self v, hG⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huX hvX
      rcases huX with hux | huy <;> rcases hvX with hvx | hvy
      · exact (huv_ne (hux.trans hvx.symm)).elim
      · have hBu : wy.1 ∈ B u := by simp only [B, hux, ↓reduceIte]; exact Or.inr ⟨wy.2, hwyH⟩
        have hBv : y ∈ B v := by simp only [B, hvy, hxy.symm, ↓reduceIte]; rfl
        exact ⟨wy.1, hBu, y, hBv, hwy_adj.symm⟩
      · have hBu : y ∈ B u := by simp only [B, huy, hxy.symm, ↓reduceIte]; rfl
        have hBv : wy.1 ∈ B v := by simp only [B, hvx, ↓reduceIte]; exact Or.inr ⟨wy.2, hwyH⟩
        exact ⟨y, hBu, wy.1, hBv, hwy_adj⟩
      · exact (huv_ne (huy.trans hvy.symm)).elim
  · have touch (a : V) (ha : a ∈ CH) (v : S) (e : G.Adj a v.val) : v.val ∈ X := by
      by_contra hv
      obtain ⟨hax,he⟩ := ha
      have ev : (G.induce Xᶜ).Adj ⟨v.val,hv⟩ ⟨a,hax⟩ := e.symm
      exact hdisjS _ v.property hv ((ConnectedComponent.sound ev.reachable).trans he)
    intro u v hne a ha b hb he
    apply induce_adj.mpr
    apply addCliqueOn_adj.mpr
    have hn := Subtype.coe_ne_coe.mpr hne
    dsimp only [B] at ha hb
    split_ifs at ha hb with hu hv
    · exact (hn (hu.trans hv.symm)).elim
    · rw [Set.mem_singleton_iff] at hb
      subst b
      rcases ha with rfl | ha
      · exact .inl (hu.symm ▸ he)
      · exact .inr ⟨hn, by simp [hu], touch _ ha v he⟩
    · rename_i hv
      rw [Set.mem_singleton_iff] at ha
      subst a
      rcases hb with rfl | hb
      · exact .inl (hv.symm ▸ he)
      · exact .inr ⟨hn, touch _ hb u he.symm, by simp [hv]⟩
    · rw [Set.mem_singleton_iff] at ha hb
      subst a b
      exact .inl he

lemma edgeSet_ncard_delete_vertex {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    G.edgeSet.ncard = (G.induce ({v}ᶜ : Set V)).edgeSet.ncard + G.degree v := by
  classical
  let _ : Fintype ↥({v}ᶜ : Set V) := Fintype.ofFinite _
  let _ : DecidableRel (G.induce ({v}ᶜ : Set V)).Adj := Classical.decRel _
  let embOut : Sym2 ↥({v}ᶜ : Set V) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let embInc : V ↪ Sym2 V :=
    ⟨fun w ↦ s(v, w), fun w₁ w₂ h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1⟩
  let E_out := (G.induce ({v}ᶜ : Set V)).edgeFinset.map embOut
  let E_inc := (G.neighborFinset v).map embInc
  have hpart : G.edgeFinset = E_out ∪ E_inc := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_union, E_out, E_inc, Finset.mem_map,
      mem_neighborFinset, embOut, embInc, Function.Embedding.coeFn_mk]
    constructor
    · intro hab
      by_cases hav : a = v
      · subst hav; exact Or.inr ⟨b, hab, rfl⟩
      · by_cases hbv : b = v
        · subst hbv; exact Or.inr ⟨a, hab.symm, Sym2.eq_swap⟩
        · refine Or.inl ⟨s(⟨a, hav⟩, ⟨b, hbv⟩), ?_, rfl⟩
          exact (G.induce ({v}ᶜ : Set V)).mem_edgeSet.mpr
            (induce_adj.mpr hab : (G.induce ({v}ᶜ : Set V)).Adj ⟨a, hav⟩ ⟨b, hbv⟩)
    · rintro (⟨e', he', heq⟩ | ⟨w, hvw, heq⟩)
      · induction e' using Sym2.ind with | _ x y =>
        have hadj_xy : G.Adj x.1 y.1 :=
          induce_adj.mp ((G.induce ({v}ᶜ : Set V)).mem_edgeSet.mp he')
        change s(x.1, y.1) = s(a, b) at heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hadj_xy, hadj_xy.symm]
      · change s(v, w) = s(a, b) at heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hvw, hvw.symm]
  have hdisj : Disjoint E_out E_inc := by
    refine Finset.disjoint_left.mpr fun e hout hinc ↦ ?_
    simp only [E_out, E_inc, Finset.mem_map, embOut, embInc,
      Function.Embedding.coeFn_mk] at hout hinc
    rcases hout with ⟨e', _, rfl⟩
    rcases hinc with ⟨w, _, heq⟩
    induction e' using Sym2.ind with | _ x y =>
    change s(v, w) = s(x.1, y.1) at heq
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact x.2 h.symm
    · exact y.2 h.symm
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, hpart, Finset.card_union_of_disjoint hdisj,
    Finset.card_map, Finset.card_map, ← (G.induce ({v}ᶜ : Set V)).coe_edgeFinset,
    Set.ncard_coe_finset, G.card_neighborFinset_eq_degree]

lemma edge_cover {V : Type*} [Finite V] (G : SimpleGraph V)
    (S₁ S₂ : Set V) (bonus : ℕ) (hle : bonus ≤ 1)
    (hb : bonus = 1 → ∃ a ∈ S₁ ∩ S₂, ∃ b ∈ S₁ ∩ S₂, G.Adj a b)
    (hcover : ∀ ⦃a b : V⦄, G.Adj a b → (a ∈ S₁ ∧ b ∈ S₁) ∨ (a ∈ S₂ ∧ b ∈ S₂)) :
    G.edgeSet.ncard + bonus ≤ (G.induce S₁).edgeSet.ncard + (G.induce S₂).edgeSet.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : Fintype ↥S₁ := Fintype.ofFinite ↥S₁
  let _ : Fintype ↥S₂ := Fintype.ofFinite ↥S₂
  let _ : DecidableRel (G.induce S₁).Adj := Classical.decRel _
  let _ : DecidableRel (G.induce S₂).Adj := Classical.decRel _
  let emb₁ : Sym2 ↥S₁ ↪ Sym2 V := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let emb₂ : Sym2 ↥S₂ ↪ Sym2 V := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hsub : G.edgeFinset ⊆ (G.induce S₁).edgeFinset.map emb₁ ∪
      (G.induce S₂).edgeFinset.map emb₂ := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    rw [Finset.mem_union]
    rcases hcover he with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine Or.inl (Finset.mem_map.mpr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩)
      rw [mem_edgeFinset, mem_edgeSet]; exact induce_adj.mpr he
    · refine Or.inr (Finset.mem_map.mpr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩)
      rw [mem_edgeFinset, mem_edgeSet]; exact induce_adj.mpr he
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset,
    ← (G.induce S₁).coe_edgeFinset, Set.ncard_coe_finset,
    ← (G.induce S₂).coe_edgeFinset, Set.ncard_coe_finset]
  let A := (G.induce S₁).edgeFinset.map emb₁
  let B := (G.induce S₂).edgeFinset.map emb₂
  have hb' : bonus ≤ (A ∩ B).card := by
    by_cases h : bonus = 1
    · obtain ⟨a,ha,b,hb,e⟩ := hb h
      rw [h]
      apply Finset.card_pos.mpr
      refine ⟨s(a,b),Finset.mem_inter.mpr ⟨?_,?_⟩⟩
      · refine Finset.mem_map.mpr ⟨s(⟨a,ha.1⟩,⟨b,hb.1⟩),?_,rfl⟩
        rw [mem_edgeFinset,mem_edgeSet]
        exact induce_adj.mpr e
      · refine Finset.mem_map.mpr ⟨s(⟨a,ha.2⟩,⟨b,hb.2⟩),?_,rfl⟩
        rw [mem_edgeFinset,mem_edgeSet]
        exact induce_adj.mpr e
    · omega
  have h := Nat.add_le_add (Finset.card_le_card hsub) hb'
  rw [Finset.card_union_add_card_inter, Finset.card_map, Finset.card_map] at h
  exact h

lemma four_le_ncard_of_closed_nbhd {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} {v : V} (hvS : v ∈ S) (hdeg3 : 3 ≤ G.degree v)
    (hnb : ∀ w : V, G.Adj v w → w ∈ S) : 4 ≤ S.ncard := by
  have hsub : insert v (G.neighborSet v) ⊆ S := by
    rintro w (rfl | hw)
    · exact hvS
    · exact hnb w hw
  have hv_not : v ∉ G.neighborSet v := G.loopless.irrefl v
  have hN_card : (G.neighborSet v).ncard = G.degree v := by
    have hset : G.neighborSet v = ↑(G.neighborFinset v) := by ext w; simp
    exact (congrArg Set.ncard hset).trans
      ((Set.ncard_coe_finset _).trans (G.card_neighborFinset_eq_degree v))
  have hins := Set.ncard_insert_of_notMem hv_not (Set.toFinite _)
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

universe u

theorem smallCut [Finite V] {G : SimpleGraph V} (hn : 4 ≤ Nat.card V)
    (h3 : ¬ G.IsVertexConnected 3) :
    ∃ X : Set V, X.ncard ≤ 2 ∧ ¬ (G.induce Xᶜ).Preconnected ∧
      (X.ncard = 2 → G.IsVertexConnected 2) := by
  have aux (k : ℕ) (hk : k ≤ 3) (h : ¬ G.IsVertexConnected k) :
      ∃ X : Set V, X.ncard < k ∧ ¬ (G.induce Xᶜ).Preconnected := by
    rw [isVertexConnected_iff] at h
    push Not at h
    have he : (k : ℕ∞) + 1 ≤ ENat.card V := by
      rw [ENat.card_eq_coe_natCard]
      exact_mod_cast (by omega : k+1 ≤ Nat.card V)
    obtain ⟨X,hX,hp⟩ := h he
    rw [← (Set.toFinite X).cast_ncard_eq] at hX
    exact ⟨X,by exact_mod_cast hX,hp⟩
  by_cases h : G.IsVertexConnected 2
  · obtain ⟨X,hX,hp⟩ := aux 3 (by decide) h3
    exact ⟨X,by omega,hp,fun _ => h⟩
  · obtain ⟨X,hX,hp⟩ := aux 2 (by decide) h
    exact ⟨X,by omega,hp,fun he => by omega⟩

private theorem completedSide [Finite V] {G : SimpleGraph V}
    (hp : G.IsTopologicallyPlanar) (hf : G.IsInducedSubgraphFree (pathGraph 6))
    {X S : Set V} (hx : X.ncard ≤ 2) (hc : X.ncard = 2 → G.IsVertexConnected 2)
    (hn : ¬ (G.induce Xᶜ).Preconnected) (H : (G.induce Xᶜ).ConnectedComponent)
    (hd : ∀ v ∈ S, ∀ hv : v ∈ Xᶜ, (G.induce Xᶜ).connectedComponentMk ⟨v,hv⟩ ≠ H) :
    ((addCliqueOn G X).induce S).IsTopologicallyPlanar ∧
      ((addCliqueOn G X).induce S).IsInducedSubgraphFree (pathGraph 6) := by
  by_cases he : X.ncard = 2
  · specialize hc he
    obtain ⟨x,y,hxy,rfl⟩ := Set.ncard_eq_two.mp he
    have hn' : ¬ (G.induce ({x,y} : Set V)ᶜ).Connected := fun h => hn h.preconnected
    obtain ⟨B,hB⟩ := side_model hc hxy hn' H hd
    exact ⟨(addCliqueOn_two_cut_isTopologicallyPlanar hp hc hxy hn').induce _,
      fun e => hf (hB.lift_path (k := 5) e)⟩
  · have eq : addCliqueOn G X = G := by
      ext a b
      rw [addCliqueOn_adj]
      refine ⟨?_,Or.inl⟩
      rintro (e|⟨hab,ha,hb⟩)
      · exact e
      · have hsub : ({a,b} : Set V) ⊆ X := by
          intro c h
          rcases h with rfl|rfl <;> assumption
        have := Set.ncard_le_ncard hsub
        rw [Set.ncard_pair hab] at this
        omega
    rw [eq]
    exact ⟨hp.induce _,hf.induce _⟩

/-- Every large counterexample with minimum degree at least three and a
small separator has a strictly smaller counterexample. -/
private theorem cutBound [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hp : G.IsTopologicallyPlanar) (hf : G.IsInducedSubgraphFree (pathGraph 6))
    (hn : 4 ≤ Nat.card V) (h3 : ¬ G.IsVertexConnected 3) (hd : ∀ v, 3 ≤ G.degree v)
    (ih : ∀ S : Set V, 3 ≤ S.ncard → S.ncard < Nat.card V →
      ∀ J : SimpleGraph S, J.IsTopologicallyPlanar → J.IsInducedSubgraphFree (pathGraph 6) →
      17 * J.edgeSet.ncard ≤ 50 * (S.ncard - 2) + 17) :
    17 * G.edgeSet.ncard ≤ 50 * (Nat.card V - 2) + 17 := by
  classical
  obtain ⟨X,hx,hp',hc⟩ := smallCut hn h3
  have hnc := hp'
  simp only [Preconnected,not_forall] at hp'
  obtain ⟨u,v,huv⟩ := hp'
  let J := G.induce Xᶜ
  let A : Set V := {a | ∃ ha : a ∈ Xᶜ, J.Reachable u ⟨a,ha⟩}
  let S := X ∪ A
  let T := Aᶜ
  have ua : u.val ∈ A := ⟨u.property, Reachable.refl _⟩
  have va : v.val ∉ A := fun h => huv h.choose_spec
  have close (a b) (ha : a ∈ A) (hb : b ∉ X) (he : G.Adj a b) : b ∈ A := by
    obtain ⟨h,r⟩ := ha
    exact ⟨hb,r.trans (show J.Adj ⟨a,h⟩ ⟨b,hb⟩ from he).reachable⟩
  have hs : 4 ≤ S.ncard := four_le_ncard_of_closed_nbhd (Or.inr ua) (hd u.val)
    (fun b he => or_iff_not_imp_left.mpr fun hb => close _ _ ua hb he)
  have ht : 4 ≤ T.ncard := four_le_ncard_of_closed_nbhd va (hd v.val)
    (fun b he hb => va (close _ _ hb v.property he.symm))
  have hxT : X ⊆ T := fun _ h ha => ha.choose h
  have hcard : S.ncard + T.ncard = Nat.card V + X.ncard := by
    have eq : S.ncard = X.ncard + A.ncard :=
      Set.ncard_union_eq (Set.disjoint_left.mpr (fun _ h ha => hxT h ha))
    have eq' : A.ncard + T.ncard = Nat.card V := Set.ncard_add_ncard_compl A
    omega
  obtain ⟨ps,fs⟩ := completedSide hp hf hx hc hnc (J.connectedComponentMk v)
    (S := S) (by
      intro a ha hax he
      have ha' := ha.resolve_left hax
      exact huv (ha'.choose_spec.trans (ConnectedComponent.exact he)))
  obtain ⟨pt,ft⟩ := completedSide hp hf hx hc hnc (J.connectedComponentMk u)
    (S := T) (fun a ha hax he => ha ⟨hax,(ConnectedComponent.exact he).symm⟩)
  have is := ih S (by omega) (by omega) _ ps fs
  have it := ih T (by omega) (by omega) _ pt ft
  have cov := edge_cover (addCliqueOn G X) S T (X.ncard - 1) (by omega) (by
    intro hx'
    obtain ⟨a,b,hab,he⟩ := Set.ncard_eq_two.mp (show X.ncard = 2 by omega)
    have hax : a ∈ X := by simp [he]
    have hbx : b ∈ X := by simp [he]
    exact ⟨a,⟨Or.inl hax,hxT hax⟩,b,⟨Or.inl hbx,hxT hbx⟩,
      addCliqueOn_adj.mpr (.inr ⟨hab,hax,hbx⟩)⟩) (by
    intro a b he
    rcases addCliqueOn_adj.mp he with e|⟨_,ha,hb⟩
    · by_cases ha : a ∈ A
      · exact .inl ⟨.inr ha,or_iff_not_imp_left.mpr fun hb => close a b ha hb e⟩
      by_cases hb : b ∈ A
      · exact .inl ⟨or_iff_not_imp_left.mpr (fun h => close b a hb h e.symm),.inr hb⟩
      exact .inr ⟨ha,hb⟩
    · exact .inl ⟨.inl ha,.inl hb⟩)
  have hle : G.edgeSet.ncard ≤ (addCliqueOn G X).edgeSet.ncard :=
    Set.ncard_le_ncard (edgeSet_mono (show G ≤ addCliqueOn G X from
      fun _ _ e => addCliqueOn_adj.mpr (.inl e)))
  omega

/-- The purely three-connected obstruction remaining after the separator proof. -/
def OrderBound : Prop :=
  ∀ {W : Type} [Finite W] {G : SimpleGraph W}, G.IsTopologicallyPlanar →
    G.IsVertexConnected 3 → G.IsInducedSubgraphFree (pathGraph 6) → Nat.card W ≤ 19

theorem upper_of_orderBound (ob : OrderBound) (k : ℕ) (hk : 3 ≤ k)
    {W : Type} [Finite W] {G : SimpleGraph W} (hc : Nat.card W = k)
    (hp : G.IsTopologicallyPlanar) (hf : G.IsInducedSubgraphFree (pathGraph 6)) :
    17 * G.edgeSet.ncard ≤ 50 * (k-2) + 17 := by
  classical
  induction k using Nat.strong_induction_on generalizing W with
  | ind k ih =>
    by_cases hs : k ≤ 19
    · have h := ncard_edgeSet_le_inducedPlanarExtremalNumber hp hf
      rw [hc, inducedPlanarExtremalNumber_pathSix_of_le_nineteen hk hs] at h
      omega
    let _ : Fintype W := Fintype.ofFinite W
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    by_cases hd : ∃ v : W, G.degree v ≤ 2
    · obtain ⟨v,hv⟩ := hd
      have hcard : Nat.card ↥({v}ᶜ : Set W) = k - 1 := by
        rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton,hc]
      have h := ih (k-1) (by omega) (by omega) hcard (hp.induce _) (hf.induce _)
      rw [edgeSet_ncard_delete_vertex G v]
      omega
    push Not at hd
    have hn : ¬ G.IsVertexConnected 3 := fun h => hs (hc ▸ ob hp h hf)
    rw [← hc]
    refine cutBound hp hf (by omega) hn hd ?_
    intro S hl hu J p f
    exact ih S.ncard (by omega) hl (Nat.card_coe_set_eq S) p f

theorem exact_of_orderBound (ob : OrderBound) : InducedPathSixPlanarTuranConjecture := by
  apply inducedPathSixPlanarTuranConjecture_iff_upper_bound.mpr
  intro n hn
  apply inducedPlanarExtremalNumber_le_iff.mpr
  intro G hp hf
  have := upper_of_orderBound ob n (by omega) (Nat.card_fin n) hp hf
  omega

end PlanarTuran
