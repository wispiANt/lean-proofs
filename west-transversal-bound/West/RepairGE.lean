module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eli Berger, Ron Holzman, "A sharp bound on the integrality gap in the 3-set cover problem",
arXiv:2606.16921 (v1), https://arxiv.org/abs/2606.16921. Original paper copyright (c) 2026
Eli Berger, Ron Holzman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

/- Uses Google DeepMind’s Berger–Holzman development (Apache 2.0).
The Gallai–Edmonds decomposition is restricted to an odd side of a cut. -/

public import Papers.arxiv_2606_16921.Coverability

public section

namespace Papers.arxiv_2606_16921.Repair

open scoped Finset _root_.Hypergraph
open _root_.Papers.arxiv_2606_16921.Hypergraph _root_.Papers.arxiv_2606_16921.SimpleGraph
open _root_.SimpleGraph (matchedOn matchedOn_def unmatchedOn_def matchedOn_add_unmatchedOn)

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {T : Finset V}

abbrev One (G : SimpleGraph V) :=
  (G.gallaiEdmondsA Finset.univ).card + 1 = (G.gallaiEdmondsComps Finset.univ).card

abbrev Near (G : SimpleGraph V) (v : V) :=
  ∃ m, G.IsMatchOn Finset.univ m ∧ ∀ w, m w = none ↔ w = v

lemma near_of_mem (ho : One G) {v : V} (hv : v ∈ G.gallaiEdmondsD Finset.univ) :
    Near G v := by
  classical
  obtain ⟨-, m, hm, hc, hn⟩ := _root_.SimpleGraph.mem_gallaiEdmondsD.mp hv
  have hs := (G.gallai_edmonds_structure Finset.univ).2
  have h := matchedOn_add_unmatchedOn Finset.univ m
  unfold One at ho
  have he : (Finset.univ.filter fun w ↦ m w = none) = {v} := by
    symm
    refine Finset.eq_of_subset_of_card_le (by simp [hn]) ?_
    rw [unmatchedOn_def] at h
    rw [Finset.card_singleton]
    omega
  exact ⟨m, hm, fun w ↦ by simpa using Finset.ext_iff.mp he w⟩

lemma mem_of_near (hodd : Odd (Fintype.card V)) {v : V} (h : Near G v) :
    One G ∧ v ∈ G.gallaiEdmondsD Finset.univ := by
  classical
  obtain ⟨m, hm, hn⟩ := h
  have hs := (G.gallai_edmonds_structure Finset.univ).2
  have h := matchedOn_add_unmatchedOn Finset.univ m
  have he : (Finset.univ.filter fun w ↦ m w = none) = {v} := by ext; simp [hn]
  rw [unmatchedOn_def, he, Finset.card_singleton] at h
  have hb := _root_.SimpleGraph.matchedOn_le_maxMatchedOn hm
  have hl := G.maxMatchedOn_le_card Finset.univ
  have hev := G.even_maxMatchedOn Finset.univ
  rw [← Finset.card_univ] at hodd
  obtain ⟨_, he₁⟩ := hodd
  obtain ⟨_, he₂⟩ := hev
  refine ⟨?_, _root_.SimpleGraph.mem_gallaiEdmondsD.mpr
    ⟨Finset.mem_univ _, m, hm, ?_, (hn v).mpr rfl⟩⟩
  · unfold One; omega
  · omega

lemma D_mono {G' : SimpleGraph V} (h : G ≤ G') (ho : One G) (hodd : Odd (Fintype.card V)) :
    G.gallaiEdmondsD Finset.univ ⊆ G'.gallaiEdmondsD Finset.univ := by
  intro v hv
  obtain ⟨m, hm, hn⟩ := near_of_mem ho hv
  exact (mem_of_near (G := G') hodd (v := v)
    ⟨m, ⟨fun a b hab ↦ ⟨Finset.mem_univ _, Finset.mem_univ _, h (hm.1 a b hab).2.2⟩, hm.2⟩, hn⟩).2

abbrev Stay (G : SimpleGraph V) (T : Finset V) := ∀ ⦃u v⦄, u ∈ T → G.Adj u v → v ∈ T

lemma cut_near (hs : Stay G T) (v : (T : Set V)) (h : Near G v.val) :
    Near (G.induce (T : Set V)) v := by
  classical
  obtain ⟨m, hm, hn⟩ := h
  let n : ↑(T : Set V) → Option (T : Set V) := fun a ↦
    (m a.val).bind fun b ↦ if hb : b ∈ T then some ⟨b, hb⟩ else none
  have hn' (a b : (T : Set V)) : n a = some b ↔ m a.val = some b.val := by
    simp only [n, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨c, hc, he⟩
      split at he
      · rw [← Option.some.inj he]; exact hc
      · cases he
    · intro he
      exact ⟨b.val, he, dite_eq_left b.property⟩
  refine ⟨n, ⟨fun a b hab ↦ ⟨Finset.mem_univ _, Finset.mem_univ _,
    (hm.1 _ _ ((hn' a b).mp hab)).2.2⟩, fun a b hab ↦
      (hn' b a).mpr (hm.2 _ _ ((hn' a b).mp hab))⟩, fun a ↦ ?_⟩
  constructor
  · intro ha
    apply Subtype.ext
    apply (hn a.val).mp
    cases he : m a.val with
    | none => rfl
    | some b =>
      have hb := hs a.property (hm.1 _ _ he).2.2
      have := (hn' a ⟨b, hb⟩).mpr he
      simp [ha] at this
  · rintro rfl
    simp [n, (hn _).mpr rfl]

lemma patch_near (hs : Stay G T) (v w : (T : Set V)) (h : Near G v.val)
    (hw : Near (G.induce (T : Set V)) w) : Near G w.val := by
  classical
  obtain ⟨m, hm, hn⟩ := h
  obtain ⟨n, hn', hnn⟩ := hw
  let p : V → Option V := fun a ↦
    if ha : a ∈ T then (n ⟨a, ha⟩).map Subtype.val else m a
  refine ⟨p, ⟨fun a b hab ↦ ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
  · by_cases ha : a ∈ T
    · simp only [p, ha, ↓reduceDIte, Option.map_eq_some_iff] at hab
      obtain ⟨b', he, rfl⟩ := hab
      exact (hn'.1 _ _ he).2.2
    · simp only [p, ha, ↓reduceDIte] at hab
      exact (hm.1 _ _ hab).2.2
  · intro a b hab
    by_cases ha : a ∈ T
    · simp only [p, ha, ↓reduceDIte, Option.map_eq_some_iff] at hab
      obtain ⟨b', he, rfl⟩ := hab
      have hb : b'.val ∈ T := b'.property
      simp [p, hb, hn'.2 _ _ he]
    · simp only [p, ha, ↓reduceDIte] at hab
      have hb : b ∉ T := fun hb ↦ ha (hs hb (hm.1 _ _ hab).2.2.symm)
      simp [p, hb, hm.2 _ _ hab]
  · intro a
    by_cases ha : a ∈ T
    · simp [p, ha, hnn, Subtype.ext_iff]
    · have hv : a ≠ v.val := fun h ↦ ha (h.symm ▸ v.property)
      have hw' : a ≠ w.val := fun h ↦ ha (h.symm ▸ w.property)
      simp [p, ha, hn, hv, hw']

lemma transfer (hs : Stay G T) (ho : One G) (hodd : Odd (Fintype.card V))
    (ht : Odd T.card) (hd : G.gallaiEdmondsD Finset.univ ⊆ T)
    {K : Finset V} (hk : K ∈ G.gallaiEdmondsComps Finset.univ)
    (ha : 1 ≤ (G.gallaiEdmondsA Finset.univ).card) :
    let J := G.induce (T : Set V)
    One J ∧ 1 ≤ (J.gallaiEdmondsA Finset.univ).card ∧
      ∃ L ∈ J.gallaiEdmondsComps Finset.univ, L.card = K.card ∧
        ∀ a : (T : Set V), a ∈ L ↔ a.val ∈ K := by
  classical
  let J := G.induce (T : Set V)
  let D := G.gallaiEdmondsD Finset.univ
  let E := J.gallaiEdmondsD Finset.univ
  obtain ⟨u, hu, hk'⟩ := _root_.SimpleGraph.mem_gallaiEdmondsComps_iff.mp hk
  let u' : (T : Set V) := ⟨u, hd hu⟩
  have htt : Odd (Fintype.card (T : Set V)) := by simpa using ht
  have hnv := near_of_mem ho hu
  have hone := (mem_of_near htt (cut_near hs u' hnv)).1
  have he (a : (T : Set V)) : a ∈ E ↔ a.val ∈ D :=
    ⟨fun h ↦ (mem_of_near hodd (patch_near hs u' a hnv (near_of_mem hone h))).2,
      fun h ↦ (mem_of_near htt (cut_near hs a (near_of_mem ho h))).2⟩
  refine ⟨hone, ?_, ?_⟩
  · obtain ⟨a, ha'⟩ := Finset.card_pos.mp ha
    obtain ⟨-, hn, b, hb, hab⟩ := _root_.SimpleGraph.mem_gallaiEdmondsA.mp ha'
    let a' : (T : Set V) := ⟨a, hs (hd hb) hab⟩
    exact Finset.card_pos.mpr ⟨a', _root_.SimpleGraph.mem_gallaiEdmondsA.mpr
      ⟨Finset.mem_univ _, fun h ↦ hn ((he a').mp h), ⟨b, hd hb⟩, (he _).mpr hb, hab⟩⟩
  let L := Finset.univ.filter fun a : (T : Set V) ↦ a.val ∈ K
  have hl (a : (T : Set V)) : a ∈ L ↔ a.val ∈ K := by simp [L]
  refine ⟨L, ?_, ?_, hl⟩
  · let f : G.induce (D : Set V) →g J.induce (E : Set (T : Set V)) :=
      ⟨fun a ↦ ⟨⟨a.val, hd a.property⟩, (he _).mpr a.property⟩, fun {_ _} h ↦ h⟩
    let g : J.induce (E : Set (T : Set V)) →g G.induce (D : Set V) :=
      ⟨fun a ↦ ⟨a.val.val, (he a.val).mp a.property⟩, fun {_ _} h ↦ h⟩
    refine _root_.SimpleGraph.mem_gallaiEdmondsComps_iff.mpr
      ⟨u', (he _).mpr hu, fun a ↦ ?_⟩
    rw [hl, hk']
    constructor
    · rintro ⟨_, ha', hr⟩
      exact ⟨(he _).mpr hu, (he _).mpr ha', hr.map f⟩
    · rintro ⟨_, ha', hr⟩
      exact ⟨hu, (he _).mp ha', hr.map g⟩
  · refine Finset.card_bij (fun a _ ↦ a.val) (fun a h ↦ (hl a).mp h)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun a h ↦ ?_)
    exact ⟨⟨a, hd (((G.gallaiEdmondsComps_props _).1 K hk).2.1 h)⟩, (hl _).mpr h, rfl⟩

end Papers.arxiv_2606_16921.Repair
