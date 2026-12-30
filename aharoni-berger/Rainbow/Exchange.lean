module
public import Rainbow.Anchors

@[expose] public section
namespace Rainbow
open Classical Finset
variable {I X Y : Type} {R S : Finset I} {E : Board I X Y}
  {U V W : Picks I X Y} {P : Finset X}

theorem join_valid {s : ℕ} (hs : Maximum E R s) (hu : Valid E R U) (hv : Valid E R V)
    (sep : ∀ a ∈ U, ∀ b ∈ V, a.1 ≠ b.1 ∧ a.2.1 ≠ b.2.1 ∧ a.2.2 ≠ b.2.2) :
    U.card + V.card ≤ s := by
  have dis : Disjoint U V := disjoint_left.mpr (fun _ a b => (sep _ a _ b).1 rfl)
  have ds : Disjoint (U : Set (I × X × Y)) (V : Set (I × X × Y)) :=
    Set.disjoint_left.mpr fun _ a b => (sep _ a _ b).1 rfl
  rw [← card_union_of_disjoint dis]
  apply hs.2
  refine ⟨fun e he => (mem_union.mp he).elim (hu.1 e) (hv.1 e),?_⟩
  simp only [coe_union,Set.injOn_union ds]
  exact ⟨⟨hu.2.1,hv.2.1,fun _ a _ b => (sep _ a _ b).1⟩,
    ⟨hu.2.2.1,hv.2.2.1,fun _ a _ b => (sep _ a _ b).2.1⟩,
    ⟨hu.2.2.2,hv.2.2.2,fun _ a _ b => (sep _ a _ b).2.2⟩⟩

noncomputable def flipRows (E : Board I X Y) : Board I Y X :=
  fun i => (E i).image Prod.swap

def revEdge (a : I × X × Y) : I × Y × X := (a.1,a.2.swap)

theorem rev_inj : Function.Injective (@revEdge I X Y) :=
  fun a b h => by simpa [revEdge] using congrArg revEdge h

theorem flip_rows {m : ℕ} (hr : Rows E R m) : Rows (flipRows E) R m := by
  intro i hi
  obtain ⟨hc,hx,hy⟩ := hr i hi
  refine ⟨by unfold flipRows;rw [card_image_of_injective _ Prod.swap_injective];exact hc,?_,?_⟩
  · intro a ha b hb eq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    exact congrArg Prod.swap (hy hu hv eq)
  · intro a ha b hb eq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    exact congrArg Prod.swap (hx hu hv eq)

theorem flip_valid (h : Valid E R U) : Valid (flipRows E) R (U.image revEdge) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact ⟨(h.1 e he).1,mem_image_of_mem Prod.swap (h.1 e he).2⟩
  all_goals
    intro a ha b hb eq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  · exact congrArg revEdge (h.2.1 hu hv eq)
  · exact congrArg revEdge (h.2.2.2 hu hv eq)
  · exact congrArg revEdge (h.2.2.1 hu hv eq)

theorem untrim_flip {D : Finset X} {H : Picks I Y X}
    (h : Valid (trim (flipRows E) D) S H) (sub : S ⊆ R) :
    Valid E R (H.image revEdge) ∧
    ∀ e ∈ H.image revEdge, e.1 ∈ S ∧ e.2.1 ∉ D ∧ e.2.2 ∈ H.image (fun a => a.2.1) := by
  refine ⟨⟨?_,(flip_valid h).2⟩,?_⟩
  · intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    obtain ⟨i,hb⟩ := h.1 e he
    obtain ⟨b,hbe,eq⟩ := mem_image.mp (mem_filter.mp hb).1
    refine ⟨sub i,?_⟩
    change e.2.swap ∈ E e.1
    rw [← eq,Prod.swap_swap]
    exact hbe
  · intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact ⟨(h.1 e he).1,(mem_filter.mp (h.1 e he).2).2,mem_image_of_mem _ he⟩

theorem minus_valid (h : Valid E S U) (sub : S ⊆ R) : Valid E R (U \ W) := by
  have s : (↑(U \ W) : Set (I × X × Y)) ⊆ U := sdiff_subset
  exact ⟨fun e he => ⟨sub (h.1 e (s he)).1,(h.1 e (s he)).2⟩,
    h.2.1.mono s,h.2.2.1.mono s,h.2.2.2.mono s⟩

theorem apart {Z : Type} {f : I × X × Y → Z} (h : Set.InjOn f (U : Set (I × X × Y)))
    (hw : W ⊆ U) {a : I × X × Y} (ha : a ∈ U \ W) : f a ∉ W.image f := by
  intro hm
  obtain ⟨b,hb,eq⟩ := mem_image.mp hm
  exact (mem_sdiff.mp ha).2 ((h (hw hb) (mem_sdiff.mp ha).1 eq) ▸ hb)

noncomputable def reserveRows (R S : Finset I) (W : Picks I X Y) :=
  R \ (S \ W.image Prod.fst)

noncomputable def other (E : Board I X Y) (P : Finset X) (W : Picks I X Y) :=
  trim (flipRows E) (P \ W.image (fun e => e.2.1))

theorem no_escape {s : ℕ} (hs : Maximum E R s) (sub : S ⊆ R) (hp : P.card = s)
    (hu : Valid E S U) (pos : U.image (fun e => e.2.1) = P) (hw : W ⊆ U)
    {y : Y} (avoid : Avoid {y} U)
    {H : Picks I Y X} (hv : Valid (other E P W) (reserveRows R S W) H)
    (cov : H.image (fun e => e.2.1) = insert y (W.image (fun e => e.2.2)))
    (hy : y ∉ W.image (fun e => e.2.2)) : False := by
  obtain ⟨hv',info⟩ := untrim_flip hv (show reserveRows R S W ⊆ R from sdiff_subset)
  have sep : ∀ a ∈ U \ W, ∀ b ∈ H.image revEdge,
      a.1 ≠ b.1 ∧ a.2.1 ≠ b.2.1 ∧ a.2.2 ≠ b.2.2 := by
    intro a ha b hb
    obtain ⟨hc,hx,hy'⟩ := info b hb
    have hat := (mem_sdiff.mp ha).1
    refine ⟨fun eq => (mem_sdiff.mp hc).2 (eq ▸ mem_sdiff.mpr
      ⟨(hu.1 a hat).1,apart hu.2.1 hw ha⟩),?_,?_⟩
    · intro eq
      have ah : a.2.1 ∈ P := pos ▸ mem_image_of_mem (fun e => e.2.1) hat
      exact hx (eq ▸ mem_sdiff.mpr ⟨ah,apart hu.2.2.1 hw ha⟩)
    · intro eq
      rw [cov,← eq] at hy'
      exact (mem_insert.mp hy').elim
        (fun h => avoid a hat (mem_singleton.mpr h)) (apart hu.2.2.2 hw ha)
  have bound := join_valid hs (minus_valid hu sub) hv' sep
  rw [card_sdiff_of_subset hw,card_image_of_injective _ rev_inj] at bound
  have cu := card_image_iff.mpr hu.2.2.1
  rw [pos] at cu
  have ch := card_image_iff.mpr hv.2.2.1
  rw [cov,card_insert_of_notMem hy,card_image_iff.mpr (hu.2.2.2.mono hw)] at ch
  omega

end Rainbow
