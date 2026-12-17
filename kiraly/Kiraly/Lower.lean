module
public import Kiraly.Defs

public section
namespace Kiraly
open SimpleGraph Finset

section Transfer
variable {L R C A : Type}

theorem transfer (f : L → R → C) (l : L → C → A) (r : R → C → A)
    (agree : ∀ x y, l x (f x y) = r y (f x y)) {b : ℕ}
    (bound : ∀ S : Finset (A × C), (∀ x, ∃ i, (l x i, i) ∈ S) →
      (∀ y, ∃ i, (r y i, i) ∈ S) → b ≤ S.card) :
    ∀ T : Finset (Component f), Covers f T → b ≤ T.card := by
  classical
  let a (i : C) : L ⊕ R → A := Sum.elim (fun x => l x i) (fun y => r y i)
  have edge (i : C) (u v : L ⊕ R) (h : (mono f i).Adj u v) : a i u = a i v := by
    cases u with
    | inl x =>
      cases v with
      | inl => exact False.elim h
      | inr y => change f x y = i at h; subst i; exact agree x y
    | inr y =>
      cases v with
      | inr => exact False.elim h
      | inl x => change f x y = i at h; subst i; exact (agree x y).symm
  have walk (i : C) (u v : L ⊕ R) (p : (mono f i).Walk u v) : a i u = a i v := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (edge i _ _ h).trans ih
  let cell (p : Component f) : A × C :=
    (ConnectedComponent.lift (a p.1) (fun u v w _ => walk p.1 u v w) p.2, p.1)
  intro T hT
  have hit (v : L ⊕ R) : ∃ i, (a i v, i) ∈ T.image cell := by
    obtain ⟨⟨i, d⟩, hp, hv⟩ := hT v
    change (mono f i).connectedComponentMk v = d at hv
    subst d
    exact ⟨i, Finset.mem_image.mpr ⟨_, hp, rfl⟩⟩
  exact (bound (T.image cell) (fun x => hit (.inl x)) (fun y => hit (.inr y))).trans
    Finset.card_image_le

end Transfer

variable {n : ℕ}
theorem agrees (x : L n) (y : R n) :
    left x (color x y) = right y (color x y) := by
  rcases y with ⟨p,w⟩
  rcases x with a | ⟨i,z⟩
  · simp [left, color, right, ord, symbol]
  simp only [color]
  split_ifs with h g
  · rcases h with ⟨rfl,rfl⟩
    simp [left, right, symbol]
  · subst i
    simp [left, right, one, two, symbol]
  · simp [one] at g
    simp [left, right, symbol, one, g]

theorem rightSees (y : R n) (i : C n) : ∃ x, color x y = i := by
  rcases y with ⟨p,z⟩
  obtain ⟨j,rfl⟩ := p.surjective i
  rcases j with _ | (_ | (_ | a))
  · exact ⟨.inr (p none,z), by simp [color]⟩
  · exact ⟨.inr (p two,z), by simp [color, one, two]⟩
  · exact ⟨.inr (p one,z), by simp [color, one, two]⟩
  · exact ⟨.inl a, rfl⟩

theorem leftSees (x : L n) (h : C n) : ∃ y, color x y = h := by
  rcases x with a | ⟨i,z⟩
  · exact ⟨(Equiv.swap (ord a) h, 0), by simp [color]⟩
  by_cases hi : i = h
  · subst i
    exact ⟨(Equiv.swap none h, z), by simp [color]⟩
  let q := Equiv.swap (one : C n) h
  let p := q.trans (Equiv.swap (q two) i)
  have ho : p one = h := by
    have hn : q one ≠ q two := q.injective.ne (by simp [one,two])
    have he : q one = h := Equiv.swap_apply_left _ _
    rw [he] at hn
    exact (congrArg (Equiv.swap (q two) i) he).trans (Equiv.swap_apply_of_ne_of_ne hn (Ne.symm hi))
  have ht : p two = i := Equiv.swap_apply_left _ _
  have hn : i ≠ p none := ht ▸ p.injective.ne (by simp [two])
  exact ⟨(p,z), by simp [color, ho, hi, hn]⟩

/-- If m distinct symbols have at most m available positions between them,
the m blocked rows plus one cell in every other row exhaust the budget. -/
private theorem count (S : Finset (A n × C n)) (hs : S.card < 2*n + 2)
    (hit : ∀ a : B n, ∃ i, (Sum.inl a,i) ∈ S)
    (D : Finset (B n)) (hd : D.Nonempty) (U : Finset (C n))
    (block : ∀ a ∈ D, ∀ i ∉ U, (Sum.inl a,i) ∈ S) : D.card + 1 ≤ U.card := by
  by_contra! h
  choose g hg using hit
  let f : B n → A n × C n := fun a => (.inl a,g a)
  let e : B n → A n := Sum.inl
  have hf : Function.Injective f := fun _ _ he => Sum.inl.inj (congrArg Prod.fst he)
  have he : Function.Injective e := fun _ _ he => Sum.inl.inj he
  let P := (D.image e) ×ˢ Uᶜ
  let Q := Dᶜ.image f
  have sub : P ∪ Q ⊆ S := by
    refine union_subset ?_ ?_
    · rintro ⟨a,i⟩ hp
      obtain ⟨ha,hi⟩ := mem_product.mp hp
      obtain ⟨a,hdm,rfl⟩ := mem_image.mp ha
      exact block a hdm i (mem_compl.mp hi)
    · intro x hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact hg a
  have dis : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro x hp hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
    obtain ⟨b,hb,hab⟩ := mem_image.mp (mem_product.mp hp).1
    exact mem_compl.mp ha ((he hab) ▸ hb)
  have hc := card_le_card sub
  rw [card_union_of_disjoint dis] at hc
  unfold P Q at hc
  rw [card_product, card_image_of_injective _ he, card_image_of_injective _ hf] at hc
  have hu := card_add_card_compl U
  have hD := card_add_card_compl D
  simp only [C,B,Fintype.card_option,Fintype.card_fin] at hu hD
  have hm := card_pos.mpr hd
  have hx : Dᶜ.card + 2 ≤ Uᶜ.card := by omega
  nlinarith [Nat.mul_le_mul_left D.card hx, Nat.mul_le_mul_right Dᶜ.card hm]

private def base : C n → B n
  | some (some a) => a
  | _ => none

private theorem matching (S : Finset (A n × C n)) (hs : S.card < 2*n + 2)
    (hit : ∀ a : B n, ∃ i, (Sum.inl a,i) ∈ S)
    (z : Z n) (hz : ∀ i, (Sum.inr z,i) ∉ S) :
    ∃ p : Equiv.Perm (C n), ∀ j, (symbol z j,p j) ∉ S := by
  let t := fun j => univ.filter fun i => (symbol z j,i) ∉ S
  suffices h : ∀ T : Finset (C n), T.card ≤ (T.biUnion t).card by
    obtain ⟨f,hf,ht⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp h
    exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩),
      fun j => (mem_filter.mp (ht j)).2⟩
  intro T
  by_cases hn : none ∈ T
  · apply (card_le_univ T).trans
    rw [← card_univ]
    apply card_le_card
    exact fun i hi => mem_biUnion.mpr ⟨none,hn,mem_filter.mpr ⟨hi,hz i⟩⟩
  rcases T.eq_empty_or_nonempty with h | h
  · simp [h]
  let D := T.image base
  let g : B n → C n := fun a => some (some a)
  have sub : T ⊆ insert one (D.image g) := by
    rintro (_ | (_ | a)) hj
    · exact (hn hj).elim
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_image.mpr ⟨a,mem_image.mpr ⟨_,hj,rfl⟩,rfl⟩)
  apply (card_le_card sub).trans
  apply (card_insert_le _ _).trans
  apply (Nat.add_le_add_right card_image_le 1).trans
  apply count S hs hit D (h.image base)
  intro a ha i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
  have eq : symbol z j = .inl (base j) := by
    rcases j with _ | (_ | b)
    · exact (hn hj).elim
    · rfl
    · rfl
  rw [← eq]
  by_contra hbad
  exact hi (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,hbad⟩⟩)

theorem obstruction (S : Finset (A n × C n))
    (hl : ∀ x, ∃ i, (left x i,i) ∈ S)
    (hr : ∀ y, ∃ i, (right y i,i) ∈ S) : 2*n + 2 ≤ S.card := by
  by_contra! hs
  obtain ⟨z,hz⟩ : ∃ z : Z n, ∀ i, (Sum.inr z,i) ∉ S := by
    by_contra! h
    choose g hg using h
    let f : Z n → A n × C n := fun a => (.inr a,g a)
    have hf : Function.Injective f := fun _ _ he => Sum.inr.inj (congrArg Prod.fst he)
    have sub : univ.image f ⊆ S := by
      intro x hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact hg a
    have hc := card_le_card sub
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin] at hc
    omega
  have hit : ∀ a : B n, ∃ i, (Sum.inl a,i) ∈ S := by
    rintro (_ | a)
    · obtain ⟨i,hi⟩ := hl (.inr (none,z))
      by_cases h : (none : C n) = i
      · exact (hz i (by simpa [left,h] using hi)).elim
      · exact ⟨i,by simpa [left,h] using hi⟩
    · exact hl (.inl a)
  obtain ⟨p,hp⟩ := matching S hs hit z hz
  obtain ⟨i,hi⟩ := hr (p,z)
  exact hp (p.symm i) (by simpa [right] using hi)

end Kiraly
