module

public import EK.Basic

@[expose] public section


open Finset
namespace EK

theorem target_one : target 1 = 28 := by decide

private def singles (F : Family 1) : Finset (Point 1) := univ.filter fun x => {x} ∈ F

private theorem mem_singles {F : Family 1} {x : Point 1} :
    x ∈ singles F ↔ {x} ∈ F := by simp [singles]

private def envelope (S : Finset (Point 1)) : Family 1 :=
  univ.powerset.filter fun A => 2 ≤ A.card ∨ (A.card = 1 ∧ A ⊆ S)

private theorem mem_envelope {A S : Finset (Point 1)} :
    A ∈ envelope S ↔ 2 ≤ A.card ∨ (A.card = 1 ∧ A ⊆ S) := by simp [envelope]

private theorem envelope_card (S : Finset (Point 1)) :
    (envelope S).card = 26 + S.card := by
  let L : Family 1 := univ.powerset.filter fun A => 2 ≤ A.card
  have hl : L.card = 26 := by unfold L; decide +kernel
  have e : envelope S = L ∪ S.image (fun x => {x}) := by
    ext A
    simp only [mem_envelope, mem_union, L, mem_filter, mem_powerset, subset_univ, true_and,
      mem_image]
    refine or_congr Iff.rfl ?_
    constructor
    · rintro ⟨h, hs⟩
      obtain ⟨x, rfl⟩ := card_eq_one.mp h
      exact ⟨x, hs (mem_singleton_self _), rfl⟩
    · rintro ⟨x,hx,rfl⟩
      simp [hx]
  rw [e, card_union_of_disjoint, hl, card_image_of_injective]
  · intro x y h
    simpa using h
  · rw [Finset.disjoint_left]
    intro A ha hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp hb
    simp [L] at ha

private theorem inside {F : Family 1} {A : Finset (Point 1)} (ha : A ∈ F) (hne : A ≠ ∅) :
    A ∈ envelope (singles F) := by
  rw [mem_envelope]
  by_cases h : 2 ≤ A.card
  · exact .inl h
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
  have he : A.card = 1 := by omega
  obtain ⟨x,rfl⟩ := card_eq_one.mp he
  exact .inr ⟨he, singleton_subset_iff.mpr (mem_singles.mpr ha)⟩

private theorem compl_card {T : Finset (Point 1)} (ht : T.card = 3) :
    (univ \ T).card = 2 := by
  rw [card_sdiff_of_subset (subset_univ _), ht]
  decide

theorem exceptional_card {T : Finset (Point 1)} (ht : T.card = 3) :
    (exceptional T).card = 28 := by
  have e : exceptional T = (envelope T).erase (univ \ T) := by
    ext
    simp [exceptional, mem_envelope, and_comm]
  rw [e, card_erase_of_mem (mem_envelope.mpr (.inl (compl_card ht).ge)),
      envelope_card, ht]

theorem exceptional_noFour {T : Finset (Point 1)} (ht : T.card = 3) :
    NoFour (exceptional T) := by
  have meet : ∀ A ∈ exceptional T, ∃ x ∈ A, x ∈ T := by
    intro A ha
    apply Finset.not_disjoint_iff.mp
    intro hd
    obtain ⟨h,hn⟩ := (mem_filter.mp ha).2
    have hs : A ⊆ univ \ T := fun x hx =>
      mem_sdiff.mpr ⟨mem_univ x, Finset.disjoint_left.mp hd hx⟩
    rcases h with h|⟨h,hs'⟩
    · exact hn (eq_of_subset_of_card_le hs ((compl_card ht).le.trans h))
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
      exact Finset.disjoint_left.mp hd hx (hs' hx)
  intro A ha B hb C hc D hd _ _ _ _ _ _ hab hac had hbc hbd hcd
  obtain ⟨a,ha',at'⟩ := meet A ha
  obtain ⟨b,hb',bt⟩ := meet B hb
  obtain ⟨c,hc',ct⟩ := meet C hc
  obtain ⟨d,hd',dt⟩ := meet D hd
  have h : 3 < T.card := three_lt_card.mpr
    ⟨a,at',b,bt,c,ct,d,dt,hab.forall_ne_finset ha' hb',hac.forall_ne_finset ha' hc',
      had.forall_ne_finset ha' hd',hbc.forall_ne_finset hb' hc',
      hbd.forall_ne_finset hb' hd',hcd.forall_ne_finset hc' hd'⟩
  omega

/-- With two singleton labels, the empty member forces every other member to
meet those labels. With just one, equality in the envelope would force all pairs. -/
private theorem exclude_empty {F : Family 1} (hf : NoFour F) (big : 28 ≤ F.card) :
    ∅ ∉ F := by
  intro h0
  let G := F.erase ∅
  have hg : 27 ≤ G.card := by
    dsimp [G]
    rw [card_erase_of_mem h0]
    omega
  by_cases h : 1 < (singles F).card
  · obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp h
    let P := (univ : Finset (Point 1)) \ {x,y}
    have hp : P.card = 3 := by
      dsimp [P]
      rw [card_sdiff_of_subset (subset_univ _), card_eq_two.mpr ⟨x,y,hxy,rfl⟩]
      decide
    have dis : Disjoint G P.powerset := by
      rw [Finset.disjoint_left]
      intro A ha hb
      obtain ⟨hne,hA⟩ := mem_erase.mp ha
      have hs := mem_powerset.mp hb
      have nx : x ∉ A := fun hx => (mem_sdiff.mp (hs hx)).2 (by simp)
      have ny : y ∉ A := fun hy => (mem_sdiff.mp (hs hy)).2 (by simp)
      exact hf ∅ h0 _ (mem_singles.mp hx) _ (mem_singles.mp hy) A hA
        (by simp) (by simp) (Ne.symm hne) (by simp [hxy])
        (fun e => nx (e ▸ mem_singleton_self _)) (fun e => ny (e ▸ mem_singleton_self _))
        (by simp) (by simp) (by simp) (disjoint_singleton.mpr hxy)
        (disjoint_singleton_left.mpr nx) (disjoint_singleton_left.mpr ny)
    have hu : (G ∪ P.powerset).card ≤ 32 := by
      apply (card_le_univ _).trans
      simp [Point]
    rw [card_union_of_disjoint dis, card_powerset, hp] at hu
    omega
  have hs : G ⊆ envelope (singles F) := fun A ha =>
    inside (mem_erase.mp ha).2 (mem_erase.mp ha).1
  have hc := card_le_card hs
  rw [envelope_card] at hc
  have e := eq_of_subset_of_card_le hs (by rw [envelope_card]; omega)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (singles F).card by omega)
  have partition : ∀ a : Point 1, ∃ B C : Finset (Point 1),
      B.card = 2 ∧ C.card = 2 ∧ a ∉ B ∧ a ∉ C ∧ Disjoint B C := by
    intro a
    have h4 : (univ \ ({a} : Finset (Point 1))).card = 4 := by
      rw [card_sdiff_of_subset (subset_univ _), card_singleton]
      decide
    obtain ⟨b,c,d,e,bc,bd,be,cd,ce,de,hset⟩ := card_eq_four.mp h4
    have na : a ∉ ({b,c,d,e} : Finset (Point 1)) := by rw [← hset]; simp
    simp only [mem_insert, mem_singleton, not_or] at na
    exact ⟨{b,c},{d,e},card_eq_two.mpr ⟨_,_,bc,rfl⟩,card_eq_two.mpr ⟨_,_,de,rfl⟩,
      by simp [na.1,na.2.1], by simp [na.2.2.1,na.2.2.2],
      by simp [Ne.symm bd,Ne.symm be,Ne.symm cd,Ne.symm ce]⟩
  obtain ⟨B,C,hb,hc',nb,nc,hd⟩ := partition x
  have pairs : ∀ A : Finset (Point 1), A.card = 2 → A ∈ F := by
    intro A ha
    apply (erase_subset ∅ F)
    change A ∈ G
    rw [e]
    exact mem_envelope.mpr (.inl ha.ge)
  exact hf _ h0 _ (mem_singles.mp hx) _ (pairs B hb) _ (pairs C hc')
    (by simp) (by intro he; simp [← he] at hb) (by intro he; simp [← he] at hc')
    (fun he => nb (he ▸ mem_singleton_self _)) (fun he => nc (he ▸ mem_singleton_self _))
    (fun he => by subst C; simp at hd; simp [hd] at hb)
    (by simp) (by simp) (by simp) (disjoint_singleton_left.mpr nb)
    (disjoint_singleton_left.mpr nc) hd

private theorem envelope_marked (S : Finset (Point 1)) : envelope S = marked 1 S := by
  ext A
  simp only [mem_envelope, marked, mem_filter, mem_powerset, subset_univ, true_and]
  by_cases h : 2 ≤ A.card
  · omega
  rcases show A.card = 0 ∨ A.card = 1 by omega with h0|h1
  · rw [card_eq_zero.mp h0]
    simp
  obtain ⟨x,rfl⟩ := card_eq_one.mp h1
  by_cases hx : x ∈ S
  · rw [inter_eq_left.mpr (singleton_subset_iff.mpr hx)]
    simp [hx]
  · rw [disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr hx)]
    simp [hx]

private theorem classify_one {F : Family 1} (hf : NoFour F) (big : 28 ≤ F.card) :
    F.card = 28 ∧ ((∃ M : Finset (Point 1), M.card = 2 ∧ F = marked 1 M) ∨
      (∃ T : Finset (Point 1), T.card = 3 ∧ F = exceptional T)) := by
  have h0 := exclude_empty hf big
  have hs : F ⊆ envelope (singles F) := fun A ha =>
    inside ha (by rintro rfl; contradiction)
  have hc := card_le_card hs
  rw [envelope_card] at hc
  by_cases h : 2 < (singles F).card
  · obtain ⟨a,ha,b,hb,c,hc',ab,ac,bc⟩ := two_lt_card.mp h
    have restrict : ∀ D ∈ F, a ∉ D → b ∉ D → c ∉ D → False := by
      intro D hd na nb nc
      exact hf _ (mem_singles.mp ha) _ (mem_singles.mp hb) _ (mem_singles.mp hc') D hd
        (by simp [ab]) (by simp [ac]) (fun e => na (e ▸ mem_singleton_self _))
        (by simp [bc]) (fun e => nb (e ▸ mem_singleton_self _))
        (fun e => nc (e ▸ mem_singleton_self _))
        (disjoint_singleton.mpr ab) (disjoint_singleton.mpr ac)
        (disjoint_singleton_left.mpr na) (disjoint_singleton.mpr bc)
        (disjoint_singleton_left.mpr nb) (disjoint_singleton_left.mpr nc)
    have ht : (singles F).card = 3 := by
      apply card_eq_three.mpr
      refine ⟨a,b,c,ab,ac,bc,?_⟩
      ext x
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hx
        by_contra! hn
        exact restrict _ (mem_singles.mp hx) (by simp [Ne.symm hn.1])
          (by simp [Ne.symm hn.2.1]) (by simp [Ne.symm hn.2.2])
      · rintro (rfl|rfl|rfl) <;> assumption
    have sub : F ⊆ exceptional (singles F) := by
      intro D hd
      refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), mem_envelope.mp (hs hd), ?_⟩
      rintro rfl
      exact restrict _ hd (by simp [ha]) (by simp [hb]) (by simp [hc'])
    have e := eq_of_subset_of_card_le sub ((exceptional_card ht).le.trans big)
    exact ⟨(congrArg Finset.card e).trans (exceptional_card ht), .inr ⟨_,ht,e⟩⟩
  · have e := eq_of_subset_of_card_le hs (by rw [envelope_card]; omega)
    exact ⟨by omega, .inl ⟨singles F, by omega, e.trans (envelope_marked _)⟩⟩

theorem one_bound {F : Family 1} (hf : NoFour F) : F.card ≤ target 1 := by
  rw [target_one]
  by_cases h : 28 ≤ F.card
  · exact (classify_one hf h).1.le
  omega

theorem one_equality {F : Family 1} (hf : NoFour F) (he : F.card = target 1) :
    (∃ M : Finset (Point 1), M.card = 2 ∧ F = marked 1 M) ∨
    (∃ T : Finset (Point 1), T.card = 3 ∧ F = exceptional T) :=
  (classify_one hf (he.trans target_one).ge).2

end EK
