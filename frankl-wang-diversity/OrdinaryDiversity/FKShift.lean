module

public import OrdinaryDiversity.FK
public import OrdinaryDiversity.FKSingle

@[expose] public section

open Finset Finset.Colex UV

namespace FranklWang.FK
variable {n t : ℕ} {a b c : Fin n} {F : Family n} {U V : Finset (Fin n)}
structure Good (a b : Fin n) (U V : Finset (Fin n)) : Prop where
  au : a ∉ U
  bu : b ∉ U
  av : a ∉ V
  bv : b ∉ V
  dis : Disjoint U V
  eq : #U = #V
  dom : ∃ p ∈ U, ∀ x ∈ V, x < p

def Minimal (F : Family n) (a b : Fin n) (U : Finset (Fin n)) :=
  ∀ K H, Good a b K H → #K < #U → compression K H F = F

theorem Good.pos (g : Good a b U V) : 0 < #U := by
  obtain ⟨p,hp,_⟩ := g.dom
  exact card_pos.mpr ⟨p,hp⟩

private theorem meets (g : Good a b U V) (h : Minimal F a b U)
    (hf : intersecting F) {X Y : Finset (Fin n)}
    (hx : X ∈ compression U V F) (hy : Y ∈ compression U V F) (hnew : X ∉ F) :
    ∃ x ∈ X, x ∈ Y := by
  by_contra! bad
  have sx : U ⊆ X := le_of_mem_compression_of_notMem hx hnew
  have du : Disjoint U Y := disjoint_left.mpr fun _ hu => bad _ (sx hu)
  have x0 := sup_sdiff_mem_of_mem_compression_of_notMem hx hnew
  have y0 : Y ∈ F := by
    by_contra ny
    have sy : U ⊆ Y := le_of_mem_compression_of_notMem hy ny
    obtain ⟨p,hp,_⟩ := g.dom
    exact bad _ (sx hp) (sy hp)
  let H := V ∩ Y
  have hp : 0 < #H := by
    obtain ⟨x,hh,hy'⟩ := hf _ x0 _ y0
    have hv := (mem_union.mp (mem_sdiff.mp hh).1).resolve_left (fun m => bad _ m hy')
    exact card_pos.mpr ⟨x,mem_inter.mpr ⟨hv,hy'⟩⟩
  have sub : H ⊆ V := inter_subset_left
  obtain ⟨p,pu,dom⟩ := g.dom
  obtain ⟨K,hpK,sk,ek⟩ := exists_subsuperset_card_eq (n := #H)
    (singleton_subset_iff.mpr pu) (by rw [card_singleton]; exact hp)
    (by rw [g.eq]; exact card_le_card sub)
  have m : (Y ⊔ K) \ H ∈ F := by
    by_cases hl : #K < #U
    · have good : Good a b K H := ⟨fun ha => g.au (sk ha),fun hb => g.bu (sk hb),
        fun ha => g.av (sub ha),fun hb => g.bv (sub hb),g.dis.mono sk sub,ek,
        p,singleton_subset_iff.mp hpK,fun x hx => dom x (sub hx)⟩
      exact sup_sdiff_mem_of_mem_compression (show Y ∈ compression K H F by
        rw [h K H good hl]; exact y0) inter_subset_right (du.mono_left sk)
    have e := eq_of_subset_of_card_le sk (le_of_not_gt hl)
    have e' := eq_of_subset_of_card_le sub (by rw [← g.eq,← ek]; omega)
    rw [e,e']
    exact sup_sdiff_mem_of_mem_compression hy (e' ▸ (show H ⊆ Y from inter_subset_right)) du
  obtain ⟨x,hx',hy'⟩ := hf _ x0 _ m
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hx'
  obtain ⟨ht,hh⟩ := mem_sdiff.mp hy'
  have hyx := (mem_union.mp ht).resolve_right (fun v => hn (sk v))
  exact hh (mem_inter.mpr ⟨(mem_union.mp hs).resolve_left (fun v => bad _ v hyx),hyx⟩)

theorem preserves (g : Good a b U V) (h : Minimal F a b U) (hf : intersecting F) :
    intersecting (compression U V F) := by
  intro X hx Y hy
  by_cases d : X ∈ F
  · by_cases e : Y ∈ F
    · exact hf _ d _ e
    obtain ⟨x,h₁,h₂⟩ := meets g h hf hy hx e
    exact ⟨x,h₂,h₁⟩
  exact meets g h hf hx hy d

-- Reversing the binary weight used in the Kruskal–Katona compression argument.
def weight (F : Family n) : ℕ := ∑ X ∈ F, ∑ x ∈ X, 2 ^ (x : ℕ)

theorem improves (g : Good a b U V) (chg : compression U V F ≠ F) :
    weight F < weight (compression U V F) := by
  obtain ⟨p,hp,dom⟩ := g.dom
  have hv := card_pos.mp (show 0 < #V by rw [← g.eq]; exact g.pos)
  have hu := card_pos.mp g.pos
  have lt : V.max' hv < U.max' hu := (dom _ (max'_mem V hv)).trans_le (le_max' U p hp)
  rw [compression] at chg ⊢
  have un : {X ∈ F | compress U V X ∈ F} ∪ {X ∈ F | compress U V X ∉ F} = F :=
    filter_union_filter_not_eq _ _
  have ne : {X ∈ F | compress U V X ∉ F}.Nonempty := by
    contrapose! chg
    rw [filter_image,chg,image_empty,union_empty]
    rwa [chg,union_empty] at un
  rw [weight,weight,sum_union compress_disjoint]
  conv_lhs => rw [← un]
  rw [sum_union (disjoint_filter_filter_not _ _ _),add_lt_add_iff_left,filter_image,sum_image compress_injOn]
  apply sum_lt_sum_of_nonempty ne
  intro X hx
  obtain ⟨m,e⟩ := mem_filter.mp hx
  have he : compress U V X ≠ X := fun h => e (h.symm ▸ m)
  have h' := he
  rw [compress,ite_ne_right_iff] at h'
  have inv : compress V U (compress U V X) = X := by
    rw [compress_of_disjoint_of_le h'.1.1 h'.1.2]
    exact compress_of_disjoint_of_le' h'.1.1 h'.1.2
  simp_rw [← sum_image Fin.val_injective.injOn]
  rw [geomSum_lt_geomSum_iff_toColex_lt_toColex le_rfl,toColex_image_lt_toColex_image Fin.val_strictMono]
  have q := Finset.UV.toColex_compress_lt_toColex lt (show compress V U (compress U V X) ≠
    compress U V X by rw [inv]; exact he.symm)
  rwa [inv] at q

theorem Good.swap (g : Good a b U V) : Good b a U V := ⟨g.bu,g.au,g.bv,g.av,g.dis,g.eq,g.dom⟩

private theorem outside {X : Finset (Fin n)} (h : c ∉ U) (g : c ∉ V) :
    c ∈ compress U V X ↔ c ∈ X := by
  rw [compress]; split
  · simp [h,g]
  rfl

theorem exclusive_shift (g : Good a b U V) :
    exclusive (compression U V F) a b = compression U V (exclusive F a b) := by
  ext X
  simp only [exclusive,mem_filter,mem_compression,outside g.au g.av,outside g.bu g.bv]
  constructor
  · rintro ⟨h,hx,hy⟩
    rcases h with ⟨p,q⟩ | ⟨p,Y,hY,rfl⟩
    · exact Or.inl ⟨⟨p,hx,hy⟩,q,hx,hy⟩
    · rw [outside g.au g.av] at hx
      rw [outside g.bu g.bv] at hy
      exact Or.inr ⟨fun h => p h.1,Y,⟨hY,hx,hy⟩,rfl⟩
  · rintro (⟨⟨p,hx,hy⟩,q,_⟩|⟨p,Y,⟨hY,hx,hy⟩,rfl⟩)
    · exact ⟨Or.inl ⟨p,q⟩,hx,hy⟩
    have ha := (outside g.au g.av).mpr hx
    have hb := mt (outside g.bu g.bv).mp hy
    exact ⟨Or.inr ⟨fun h => p ⟨h,ha,hb⟩,Y,hY,rfl⟩,ha,hb⟩

/-- A coordinate outside the receiving set cannot lose avoiders. -/
theorem avoidance_mono (h : c ∉ U) :
    #(avoiding F c) ≤ #(avoiding (compression U V F) c) := by
  rw [← card_compression U V (avoiding F c)]
  apply card_le_card
  intro X hx
  rcases mem_compression.mp hx with ⟨x,y⟩|⟨g,Y,hy,rfl⟩
  · exact mem_filter.mpr ⟨mem_compression.mpr (Or.inl ⟨(mem_filter.mp x).1,(mem_filter.mp y).1⟩),
      (mem_filter.mp x).2⟩
  obtain ⟨m,k⟩ := mem_filter.mp hy
  apply mem_filter.mpr
  refine ⟨compress_mem_compression m,?_⟩
  rw [compress]
  split
  · exact fun e => (mem_union.mp (mem_sdiff.mp e).1).elim k h
  exact k

theorem avoidance_le : #(avoiding F c) ≤ #(avoiding (compression U V F) c) +
    #(F.filter (fun X => Disjoint U X ∧ V ⊆ X)) := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro X h
  obtain ⟨m,hc⟩ := mem_filter.mp h
  by_cases e : Disjoint U X ∧ V ⊆ X
  · exact mem_union_right _ (mem_filter.mpr ⟨m,e⟩)
  have he : compress U V X = X := ite_eq_right e
  exact mem_union_left _ (mem_filter.mpr ⟨he ▸ compress_mem_compression (u:=U) (v:=V) m,hc⟩)

end FranklWang.FK
