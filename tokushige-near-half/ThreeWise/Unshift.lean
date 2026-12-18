module

public import ThreeWise.Exchange

@[expose] public section

open Finset
namespace ThreeWise
variable {n a b c u : ℕ} {x y : Fin n} {E F G : Family n} {A B C D : Finset (Fin n)}

private theorem same_card (h : compress x y E = ball C a) :
    E.card = (ball C a).card := by rw [← h,compress_card]

private theorem fixed (h : compress x y E = ball C a) (hn : ¬ (x ∈ C ∧ y ∉ C)) :
    E = ball C a := by
  apply eq_of_subset_of_card_le _ (same_card h).ge
  intro X hx
  have hm : move E x y X ∈ ball C a := h ▸ mem_image_of_mem _ hx
  unfold move at hm
  split at hm
  · next he =>
    rw [mem_ball] at hm ⊢
    by_cases hxy : x ∈ C
    · have hy : y ∈ C := by tauto
      have eq : sw x y X ∩ C = sw x y (X ∩ C) := by
        rw [show sw x y (X ∩ C) = sw x y X ∩ sw x y C from map_inter _ _,
          sw_fixed (iff_of_true hxy hy)]
      rwa [eq,card_sw] at hm
    refine (card_le_card ?_).trans hm
    intro i hi
    obtain ⟨hi,hc⟩ := mem_inter.mp hi
    have hh : i ≠ x := by rintro rfl; contradiction
    exact mem_inter.mpr ⟨by
      have ne : i ≠ y := by rintro rfl; exact he.2.1 hi
      simpa [Equiv.swap_apply_of_ne_of_ne hh ne] using hi,hc⟩
  exact hm

private def choice (E : Family n) (C : Finset (Fin n)) (A : Finset (Fin n)) :=
  A ∪ Cᶜ ∈ E

private def rep (E : Family n) (C : Finset (Fin n)) (x y : Fin n) (A : Finset (Fin n)) :=
  if A ∪ Cᶜ ∈ E then A ∪ Cᶜ else sw x y (A ∪ Cᶜ)

private theorem rep_spec (h : compress x y E = ball C a) (hx : x ∈ C) (hy : y ∉ C)
    (ha : A ∈ (C.erase x).powersetCard a) :
    rep E C x y A ∈ E ∧ A ⊆ rep E C x y A ∧ Cᶜ.erase y ⊆ rep E C x y A ∧
    (choice E C A → y ∈ rep E C x y A) ∧ (¬choice E C A → x ∈ rep E C x y A) := by
  obtain ⟨hs,he⟩ := mem_powersetCard.mp ha
  have hb : A ∪ Cᶜ ∈ compress x y E := by
    rw [h,mem_ball,show (A ∪ Cᶜ) ∩ C = A by
      ext i
      have : i ∈ A → i ∈ C := fun h => (mem_erase.mp (hs h)).2
      simp only [mem_inter,mem_compl,mem_union]
      tauto,he]
  have hh := (compress_mem.mp hb).1
  unfold rep choice
  split
  · next h0 =>
    exact ⟨h0,subset_union_left,(erase_subset _ _).trans subset_union_right,
      fun _ => mem_union.mpr (Or.inr (mem_compl.mpr hy)),fun h' => (h' h0).elim⟩
  · next h0 =>
    refine ⟨hh.resolve_left h0,?_,?_,fun h' => (h0 h').elim,fun _ => by simp [hy]⟩
    · intro i hi
      obtain ⟨hn,hc⟩ := mem_erase.mp (hs hi)
      have hn' : i ≠ y := by rintro rfl; contradiction
      simp [Equiv.swap_apply_of_ne_of_ne hn hn',hi]
    · intro i hi
      obtain ⟨hn,hc⟩ := mem_erase.mp hi
      have hn' : i ≠ x := by rintro rfl; exact mem_compl.mp hc hx
      simp [Equiv.swap_apply_of_ne_of_ne hn' hn,mem_compl.mp hc]

private theorem agree (hc : Cross u E F G) (hx : x ∈ C) (hy : y ∉ C)
    (hu : n-C.card+a+b+c = u)
    (he : compress x y E = ball C a) (hf : compress x y F = ball C b)
    (hg : compress x y G = ball C c) (ha : A ∈ (C.erase x).powersetCard a)
    (hb : B ∈ (C.erase x).powersetCard b) (hd : D ∈ (C.erase x).powersetCard c)
    (hab : Disjoint A B) (hd' : Disjoint (A ∪ B) D) :
    (choice E C A ↔ choice F C B) ∧ (choice E C A ↔ choice G C D) := by
  obtain ⟨h1,s1,f1,y1,x1⟩ := rep_spec he hx hy ha
  obtain ⟨h2,s2,_,y2,x2⟩ := rep_spec hf hx hy hb
  obtain ⟨h3,s3,_,y3,x3⟩ := rep_spec hg hx hy hd
  let T := rep E C x y A ∪ rep F C x y B ∪ rep G C x y D
  have le : T.card ≤ u := hc _ h1 _ h2 _ h3
  have no : ¬(x ∈ T ∧ y ∈ T) := by
    rintro ⟨xt,yt⟩
    have sub : A ∪ B ∪ D ⊆ C.erase x := union_subset (union_subset
      (mem_powersetCard.mp ha).1 (mem_powersetCard.mp hb).1) (mem_powersetCard.mp hd).1
    have dis : Disjoint Cᶜ (A ∪ B ∪ D) := disjoint_left.mpr fun _ h h' =>
      mem_compl.mp h (mem_erase.mp (sub h')).2
    have ne : x ∉ Cᶜ ∪ (A ∪ B ∪ D) := by
      intro h
      exact (mem_union.mp h).elim (fun h' => mem_compl.mp h' hx)
        (fun h' => (mem_erase.mp (sub h')).1 rfl)
    have fs : Cᶜ ⊆ T := by
      intro i hi
      by_cases e : i = y
      · exact e.symm ▸ yt
      exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (f1 (mem_erase.mpr ⟨e,hi⟩)))))
    have hh := card_le_card (insert_subset xt (union_subset fs
      (union_subset_union (union_subset_union s1 s2) s3)))
    rw [card_insert_of_notMem ne,card_union_of_disjoint dis,card_union_of_disjoint hd',
      card_union_of_disjoint hab,card_compl,Fintype.card_fin,(mem_powersetCard.mp ha).2,
      (mem_powersetCard.mp hb).2,(mem_powersetCard.mp hd).2] at hh
    omega
  unfold T at no
  simp only [mem_union] at no
  grind

private theorem extend_top (hx : x ∈ C) (le : a < C.card)
    (hX : A ∈ ball C a) (hn : x ∉ A) :
    ∃ B ∈ (C.erase x).powersetCard a, A ⊆ B ∪ Cᶜ := by
  have sub : A ∩ C ⊆ C.erase x := by
    intro i hi
    obtain ⟨hi,hc⟩ := mem_inter.mp hi
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,hc⟩
  obtain ⟨B,hb,hs,he⟩ := exists_subsuperset_card_eq sub (mem_ball.mp hX)
    (by rw [card_erase_of_mem hx]; omega)
  refine ⟨B,mem_powersetCard.mpr ⟨hs,he⟩,?_⟩
  intro i hi
  by_cases h : i ∈ C
  · exact mem_union.mpr (Or.inl (hb (mem_inter.mpr ⟨hi,h⟩)))
  exact mem_union.mpr (Or.inr (mem_compl.mpr h))

private theorem recover (h : compress x y E = ball C a) (he : Down E)
    (hx : x ∈ C) (le : a < C.card)
    (hh : ∀ A ∈ (C.erase x).powersetCard a, choice E C A) : E = ball C a := by
  symm
  apply eq_of_subset_of_card_le _ (same_card h).le
  intro X hX
  by_cases hi : x ∈ X
  · exact ((compress_mem.mp (show X ∈ compress x y E by rwa [h])).2.1 hi).1
  obtain ⟨A,hA,hs⟩ := extend_top hx le hX hi
  exact he _ (hh A hA) X hs

private theorem recover_sw (h : compress x y E = ball C a) (he : Down E)
    (hx : x ∈ C) (hy : y ∉ C) (le : a < C.card)
    (hh : ∀ A ∈ (C.erase x).powersetCard a, ¬choice E C A) : E = ball (sw x y C) a := by
  symm
  apply eq_of_subset_of_card_le
  · intro X hX
    have hs : sw x y X ∈ ball C a := by
      have eq : sw x y X ∩ C = sw x y (X ∩ sw x y C) := by
        rw [show sw x y (X ∩ sw x y C) = sw x y X ∩ sw x y (sw x y C) from map_inter _ _,sw_sw]
      rwa [mem_ball,eq,card_sw,← mem_ball]
    by_cases hi : x ∈ sw x y X
    · have hm := ((compress_mem.mp (show sw x y X ∈ compress x y E by rwa [h])).2.1 hi).2
      simpa using hm
    obtain ⟨A,hA,hsub⟩ := extend_top hx le hs hi
    have hm := (rep_spec h hx hy hA).1
    rw [rep,if_neg (show A ∪ Cᶜ ∉ E from hh A hA)] at hm
    exact he _ hm X (by simpa using sw_mono x y hsub)
  · rw [same_card h,card_ball,card_ball,card_sw]

/-- One-step rigidity with arbitrary caps. No balancing or optimality is required. -/
theorem unshift (hc : Cross u E F G) (he : Down E) (hf : Down F) (hg : Down G)
    (hu : n-C.card+a+b+c = u) (hn : u < n)
    (e : compress x y E = ball C a) (f : compress x y F = ball C b)
    (g : compress x y G = ball C c) :
    ∃ V : Finset (Fin n), V.card = C.card ∧ E = ball V a ∧ F = ball V b ∧ G = ball V c := by
  by_cases h : x ∈ C ∧ y ∉ C
  · obtain ⟨hx,hy⟩ := h
    have hs : a+b+c ≤ (C.erase x).card := by rw [card_erase_of_mem hx]; omega
    obtain ⟨t,ht,ht',ht''⟩ := consensus (choice E C) (choice F C) (choice G C) hs
      (fun _ hA _ hB _ hD h1 h2 => agree hc hx hy hu e f g hA hB hD h1 h2)
    by_cases h0 : t
    · exact ⟨C,rfl,recover e he hx (by omega) (fun A ha => (ht A ha).mpr h0),
        recover f hf hx (by omega) (fun A ha => (ht' A ha).mpr h0),
        recover g hg hx (by omega) (fun A ha => (ht'' A ha).mpr h0)⟩
    exact ⟨sw x y C,card_sw _ _ _,recover_sw e he hx hy (by omega)
      (fun A ha => mt (ht A ha).mp h0),recover_sw f hf hx hy (by omega)
      (fun A ha => mt (ht' A ha).mp h0),recover_sw g hg hx hy (by omega)
      (fun A ha => mt (ht'' A ha).mp h0)⟩
  exact ⟨C,rfl,fixed e h,fixed f h,fixed g h⟩

end ThreeWise
