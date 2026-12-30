module
public import Ekns.Group

@[expose] public section
namespace EKNS
open Finset MulAction

def live (s : Mask) : Bool :=
  decide (2 ≤ (s ∩ s.map flip.toEmbedding).card ∧ (s ∩ s.map flip.toEmbedding).card < 4)

def middle := (univ.powersetCard 4 : Finset Mask).filter fun s => live s || live sᶜ

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem middle_card : middle.card = 48 := by decide +kernel

theorem restrict_mask (G : Type) [Group G] [Finite G] [MulAction G I] [IsPretransitive G I]
    (z : G) (sq : z ^ 2 = 1) (hz : ∀ i : I, z • i ≠ i) (hc : ∀ g, g * z = z * g)
    (e : Perm) (he : ∀ i : I, e (z • i) = flip (e i))
    (s : Mask) (hit : ∀ g : G, ∃ i ∈ s, g • i ∈ s) :
    4 ≤ s.card ∧ (s.card = 4 → live (s.map e.toEmbedding)) := by
  let p : Perm := toPerm z
  let u := s.map p.toEmbedding
  have zz (i : I) : z • z • i = i := by rw [← mul_smul, ← pow_two, sq, one_smul]
  have mem (i : I) (hi : i ∈ s) : z • i ∈ u := mem_map.mpr ⟨i, hi, rfl⟩
  have big : 4 < (s ∪ u).card := by
    by_contra! small
    refine move G _ small z hz hc ?_ ?_
    · intro i hi
      rcases mem_union.mp hi with h|h
      · exact mem_union_right _ (mem _ h)
      obtain ⟨j,hj,rfl⟩ := mem_map.mp h
      exact mem_union_left _ (show z • z • j ∈ s by rwa [zz])
    intro g
    obtain ⟨i,hi,hgi⟩ := hit g
    exact ⟨i,mem_union_left _ hi,mem_union_left _ hgi⟩
  obtain ⟨i,hi,hzi⟩ := hit z
  have two : 1 < (s ∩ u).card := by
    have hiu := mem _ hzi
    rw [zz] at hiu
    exact one_lt_card.mpr ⟨_, mem_inter.mpr ⟨hzi,mem _ hi⟩, _, mem_inter.mpr ⟨hi,hiu⟩, hz i⟩
  have c := card_union_add_card_inter s u
  rw [show u.card = s.card from card_map _] at c
  refine ⟨by omega, fun h => ?_⟩
  have eq : (s.map e.toEmbedding).map flip.toEmbedding = u.map e.toEmbedding := by
    unfold u
    rw [map_map, map_map]
    congr 1
    ext j : 1
    exact (he j).symm
  simp only [live, eq, ← map_inter, card_map, decide_eq_true_eq]
  omega

def aut (U : Finset Mask) : Subgroup Perm where
  carrier := {p | ∀ s : Mask, s ∈ U ↔ s.map p.toEmbedding ∈ U}
  one_mem' := by intro s; change s ∈ U ↔ s.map (Function.Embedding.refl _) ∈ U; simp
  mul_mem' := by
    intro p q hp hq s
    exact (hq s).trans ((hp _).trans (by rw [map_map]; rfl))
  inv_mem' := by
    intro p hp s
    refine Iff.trans ?_ (hp _).symm
    simp [map_map]

theorem mask_bound (U V : Finset Mask)
    (inter : ∀ s ∈ U, ∀ t ∈ U, ∃ i ∈ s, i ∈ t)
    (symm : ∀ i j : I, ∃ σ : Perm, σ i = j ∧
      ∀ s : Mask, s ∈ U ↔ s.map σ.toEmbedding ∈ U)
    (cover : ∀ s ∈ V, ∃ t ∈ U, t ⊆ s) :
    (∀ s ∈ V, 4 ≤ s.card) ∧ (V.filter fun s => s.card = 4).card ≤ 24 := by
  classical
  have : IsPretransitive (aut U) I := by
    constructor
    intro i j
    obtain ⟨p,hp,hm⟩ := symm i j
    exact ⟨⟨p,hm⟩,hp⟩
  let P : Sylow 2 (aut U) := default
  have := sylow_transitive (aut U) P
  obtain ⟨z,sq,hz,hc⟩ := central P P.isPGroup
  obtain ⟨e,he⟩ := normalize (toPermHom P I z) (by rw [← map_pow,sq,map_one]) hz
  have good (s) (hs : s ∈ V) := restrict_mask P z sq hz hc e he s (by
    intro g
    obtain ⟨t,ht,sub⟩ := cover s hs
    obtain ⟨i,hi,hgi⟩ := inter t ht _ ((g.val.property t).mp ht)
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hgi
    exact ⟨j,sub hj,sub hi⟩)
  refine ⟨fun s hs => (good s hs).1, ?_⟩
  let R := V.filter fun s => s.card = 4
  let T := R.image (Finset.map e.toEmbedding)
  have tc : T.card = R.card := card_image_iff.mpr (map_injective _).injOn
  have pair (s) (hs : s ∈ T) : s.card = 4 ∧ live s := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    obtain ⟨h,h4⟩ := mem_filter.mp ht
    exact ⟨(card_map _).trans h4,(good _ h).2 h4⟩
  have sub : T ∪ T.image (fun s => sᶜ) ⊆ middle := by
    intro s hs
    rcases mem_union.mp hs with h|h
    · simp [middle, (pair s h).1, (pair s h).2]
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    simp [middle, card_compl, I, (pair t ht).1, (pair t ht).2]
  have dis : Disjoint T (T.image (fun s => sᶜ)) := by
    apply disjoint_left.mpr
    intro s hs h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨v,hv,eq⟩ := mem_image.mp hs
    obtain ⟨a,ha,sa⟩ := cover u (mem_filter.mp hu).1
    obtain ⟨b,hb,sb⟩ := cover v (mem_filter.mp hv).1
    obtain ⟨i,hi,hj⟩ := inter a ha b hb
    have h1 : e i ∈ v.map e.toEmbedding := mem_map.mpr ⟨i,sb hj,rfl⟩
    rw [eq] at h1
    exact mem_compl.mp h1 (mem_map.mpr ⟨i,sa hi,rfl⟩)
  have le := card_le_card sub
  rw [middle_card,card_union_of_disjoint dis,card_image_iff.mpr compl_injective.injOn,tc] at le
  change R.card ≤ 24
  omega
