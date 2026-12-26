module

public import CrossUniform.Coordinates

@[expose] public section

open Finset
namespace CrossUniform
open Orders
variable {n M N k t s r : ℕ} {P Q : ℕ → Fin n} {A B : Family n} {X Y F G : Point n}

theorem Frame.parts (fr : Frame M N P Q) (F : Point n) :
    (F ∩ ground M P).card + (F ∩ ground N Q).card = F.card := by
  rw [← card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right fr.disj),
    ← inter_union_distrib_left,fr.cover,inter_univ]

theorem Frame.balance (fr : Frame M N P Q) (F : Point n) :
    (ground M P \ F).card + F.card = M + (F ∩ ground N Q).card := by
  have := fr.parts F
  have := card_sdiff_add_card_inter (ground M P) F
  rw [inter_comm,ground_card fr.left] at this
  omega

theorem Frame.minimal (fr : Frame M N P Q) (ha : Shifted A)
    (h : request (ground M P) (ground N Q) A X Y) :
    ∃ F ∈ A, X ⊆ ground M P \ F ∧ Y ⊆ F ∩ ground N Q ∧
      (X = ground M P \ F ∨ Y = F ∩ ground N Q) := by
  let J := ground M P
  let K := ground N Q
  obtain ⟨F,hf,hx,hy⟩ := h
  suffices ∀ d : ℕ, ∀ F ∈ A, X ⊆ J \ F → Y ⊆ F ∩ K → (F ∩ K).card < d →
      ∃ F ∈ A, X ⊆ J \ F ∧ Y ⊆ F ∩ K ∧ (X = J \ F ∨ Y = F ∩ K) from
    this _ F hf hx hy (Nat.lt_succ_self _)
  intro d
  induction d with
  | zero => intro F _ _ _ h;omega
  | succ d ih =>
    intro F hf hx hy h
    by_cases e : J \ F ⊆ X
    · exact ⟨F,hf,hx,hy,Or.inl (Subset.antisymm hx e)⟩
    by_cases e' : F ∩ K ⊆ Y
    · exact ⟨F,hf,hx,hy,Or.inr (Subset.antisymm hy e')⟩
    obtain ⟨i,hi,hix⟩ := not_subset.mp e
    obtain ⟨j,hj,hjy⟩ := not_subset.mp e'
    obtain ⟨hiJ,hiF⟩ := mem_sdiff.mp hi
    obtain ⟨hjF,hjK⟩ := mem_inter.mp hj
    apply ih _ (ha F hf i j (fr.before i hiJ j hjK) hiF hjF)
    · intro z hz
      have hne : z ≠ i := fun e => hix (e ▸ hz)
      obtain ⟨hz1,hz2⟩ := mem_sdiff.mp (hx hz)
      exact mem_sdiff.mpr ⟨hz1,by simp [hne,hz2]⟩
    · intro z hz
      have hne : z ≠ j := fun e => hjy (e ▸ hz)
      obtain ⟨hz1,hz2⟩ := mem_inter.mp (hy hz)
      exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hne,hz1⟩),hz2⟩
    · have he : insert i (F.erase j) ∩ K = (F ∩ K).erase j := by
        rw [insert_inter_of_notMem (disjoint_left.mp fr.disj hiJ)]
        ext; simp [K]
      rw [he,card_erase_of_mem hj]
      have := card_pos.mpr (show (F ∩ K).Nonempty from ⟨_,hj⟩)
      omega

theorem Frame.exact_request (fr : Frame M N P Q) (ha : Shifted A)
    (hu : A ⊆ layer n k) (h : request (ground M P) (ground N Q) A X Y)
    (hc : X.card+k = M+Y.card) :
    ∃ F ∈ A, X = ground M P \ F ∧ Y = F ∩ ground N Q := by
  obtain ⟨F,hf,hx,hy,e⟩ := fr.minimal ha h
  have hb := fr.balance F
  rw [mem_layer.mp (hu hf)] at hb
  rcases e with e|e
  · subst X; exact ⟨F,hf,rfl,eq_of_subset_of_card_le hy (by omega)⟩
  · subst Y; exact ⟨F,hf,eq_of_subset_of_card_le hx (by omega),rfl⟩

theorem Frame.forbid (fr : Frame M N P Q) (ha : Shifted A) (hc : admissible k t A B)
    (hk : k = t+s+r) (hm : M = t+2*s) (hg : G ∈ B)
    (y : ℤ) (hgy : ((ground M P \ G).card : ℤ) = s+y)
    (hx : X ⊆ G ∩ ground M P) (hy : Y ⊆ ground N Q \ G)
    (hxc : X.card = ask s (1-y)) (hyc : Y.card = ask r (1-y)) :
    ¬ request (ground M P) (ground N Q) A X Y := by
  intro h
  obtain ⟨F,hf,h1,h2,e⟩ := fr.minimal ha h
  have hl : ((F ∩ G) ∩ ground M P).card + X.card ≤ (G ∩ ground M P).card := by
    have hd : Disjoint ((F ∩ G) ∩ ground M P) X := disjoint_left.mpr fun i hi hix =>
      (mem_sdiff.mp (h1 hix)).2 (mem_inter.mp (mem_inter.mp hi).1).1
    rw [← card_union_of_disjoint hd]
    exact card_le_card (union_subset (inter_subset_inter inter_subset_right Subset.rfl) hx)
  have hr : ((F ∩ G) ∩ ground N Q).card + Y.card ≤ (F ∩ ground N Q).card := by
    have hd : Disjoint ((F ∩ G) ∩ ground N Q) Y := disjoint_left.mpr fun i hi hiy =>
      (mem_sdiff.mp (hy hiy)).2 (mem_inter.mp (mem_inter.mp hi).1).2
    rw [← card_union_of_disjoint hd]
    exact card_le_card (union_subset (inter_subset_inter inter_subset_left Subset.rfl) h2)
  have hb := fr.balance F
  rw [mem_layer.mp (hc.1 hf)] at hb
  have hgg := card_sdiff_add_card_inter (ground M P) G
  rw [inter_comm,ground_card fr.left] at hgg
  have := fr.parts (F ∩ G)
  have := hc.2.2 F hf G hg
  unfold ask at hxc hyc
  rcases e with e|e
  · have := congrArg card e;omega
  · have := congrArg card e;omega

end CrossUniform
