module

public import ArStar.Orbit
public import ArStar.Basic

@[expose] public section

/-! Smallest representatives of the colours, and the pairs of representatives that do not cross. -/

namespace ArStar

set_option linter.unusedSectionVars false

open Finset Pointwise

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- `R i` is a smallest set of colour `i`. -/
def IsRep (f : Finset W → ℕ) (R : ℕ → Finset W) : Prop :=
  ∀ i ∈ colours f, R i ≠ ∅ ∧ R i ≠ univ ∧ f (R i) = i ∧
    ∀ S : Finset W, S ≠ ∅ → S ≠ univ → f S = i → (R i).card ≤ S.card

lemma exists_rep (f : Finset W → ℕ) : ∃ R : ℕ → Finset W, IsRep f R := by
  have : ∀ i : ℕ, ∃ R : Finset W, i ∈ colours f → R ≠ ∅ ∧ R ≠ univ ∧ f R = i ∧
      ∀ S : Finset W, S ≠ ∅ → S ≠ univ → f S = i → R.card ≤ S.card := by
    intro i
    by_cases hi : i ∈ colours f
    · obtain ⟨S, h0, h1, h2⟩ := mem_colours.1 hi
      obtain ⟨R, hR, hmin⟩ := exists_min_image ((proper W).filter fun S => f S = i) card
        ⟨S, by simp [h0, h1, h2]⟩
      simp only [mem_filter, mem_proper] at hR hmin
      exact ⟨R, fun _ => ⟨hR.1.1, hR.1.2, hR.2, fun S a b c => hmin S ⟨⟨a, b⟩, c⟩⟩⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  choose R hR using this
  exact ⟨R, hR⟩

section
variable {f : Finset W → ℕ} (hf : Good f) {R : ℕ → Finset W} (hR : IsRep f R)
include hf hR

lemma rep_card_le {i : ℕ} (hi : i ∈ colours f) : 2 * (R i).card ≤ Fintype.card W := by
  obtain ⟨h0, h1, h2, h3⟩ := hR i hi
  have := h3 (R i)ᶜ (by simpa [compl_eq_empty_iff] using h1) (by simpa [compl_eq_univ_iff] using h0)
    ((hf.compl _ h0 h1).trans h2)
  rw [card_compl] at this
  have := card_le_univ (R i)
  omega

omit hf in
lemma rep_pos {i : ℕ} (hi : i ∈ colours f) : 0 < (R i).card :=
  card_pos.2 (nonempty_iff_ne_empty.2 (hR i hi).1)

omit hf in
lemma rep_ne {i j : ℕ} (hi : i ∈ colours f) (hj : j ∈ colours f) (hij : i ≠ j) : R i ≠ R j := by
  intro h
  apply hij
  rw [← (hR i hi).2.2.1, ← (hR j hj).2.2.1, h]

lemma nested_colour {i j : ℕ} (hi : i ∈ colours f) (hj : j ∈ colours f) (hij : i ≠ j)
    (hs : R i ⊆ R j) : R j \ R i ≠ ∅ ∧ f (R j \ R i) = i := by
  obtain ⟨hi0, hi1, hi2, hi3⟩ := hR i hi
  obtain ⟨hj0, hj1, hj2, hj3⟩ := hR j hj
  have hne : R j \ R i ≠ ∅ := by
    intro h
    exact rep_ne hR hi hj hij (Subset.antisymm hs (sdiff_eq_empty_iff_subset.1 h))
  refine ⟨hne, ?_⟩
  by_contra hD
  have hu : R i ∪ (R j \ R i) = R j := union_sdiff_of_subset hs
  have hDj : f (R j \ R i) ≠ j := by
    intro h
    have h1 : R j \ R i ≠ univ := by
      intro h'
      apply hj1; rw [eq_univ_iff_forall] at h' ⊢
      exact fun x => (mem_sdiff.1 (h' x)).1
    have := hj3 _ hne h1 h
    rw [card_sdiff_of_subset hs] at this
    have := card_le_card hs
    have := rep_pos hR hi
    omega
  have := hf.tri (R i) (R j \ R i) hi0 hne disjoint_sdiff (by rw [hu]; exact hj1)
    (by rw [hi2]; exact fun h => hD h.symm)
  rw [hu, hj2, hi2] at this
  rcases this with h | h
  · exact hij h.symm
  · exact hDj h.symm

lemma disj_colour {i j : ℕ} (hi : i ∈ colours f) (hj : j ∈ colours f) (hij : i ≠ j)
    (hd : Disjoint (R i) (R j)) : (R i ∪ R j)ᶜ ≠ ∅ ∧ (f (R i ∪ R j)ᶜ = i ∨ f (R i ∪ R j)ᶜ = j) := by
  obtain ⟨hi0, hi1, hi2, hi3⟩ := hR i hi
  obtain ⟨hj0, hj1, hj2, hj3⟩ := hR j hj
  have hu : R i ∪ R j ≠ univ := by
    intro h
    have : R j = (R i)ᶜ := by
      ext x
      have hx : x ∈ R i ∪ R j := h ▸ mem_univ x
      rw [mem_compl]
      rw [mem_union] at hx
      rw [Finset.disjoint_left] at hd
      exact ⟨fun h h' => hd h' h, fun h => hx.resolve_left h⟩
    apply hij
    rw [← hi2, ← hj2, this, hf.compl _ hi0 hi1]
  have h0 : R i ∪ R j ≠ ∅ := fun h => hi0 (union_eq_empty.1 h).1
  refine ⟨fun h => hu ((compl_eq_empty_iff _).1 h), ?_⟩
  rw [hf.compl _ h0 hu]
  have := hf.tri (R i) (R j) hi0 hj0 hd hu (by rw [hi2, hj2]; exact hij)
  rwa [hi2, hj2] at this

/-- The third part of a non-crossing pair. -/
def third (R : ℕ → Finset W) (q : ℕ × ℕ) : Finset W :=
  if R q.1 ⊆ R q.2 then R q.2 \ R q.1 else (R q.1 ∪ R q.2)ᶜ

/-- Ordering of the colours by size of the representative. -/
def before (R : ℕ → Finset W) (i j : ℕ) : Prop :=
  (R i).card < (R j).card ∨ ((R i).card = (R j).card ∧ i < j)

omit hf hR in
instance (R : ℕ → Finset W) (i j : ℕ) : Decidable (before R i j) := by
  unfold before; infer_instance

omit hf hR in
lemma before.asymm {R : ℕ → Finset W} {i j : ℕ} (h : before R i j) : ¬ before R j i := by
  unfold before at *; omega

omit hf hR in
lemma before.ne {R : ℕ → Finset W} {i j : ℕ} (h : before R i j) : i ≠ j := by
  rintro rfl; unfold before at h; omega

omit hf hR in
lemma before_or {R : ℕ → Finset W} {i j : ℕ} (h : i ≠ j) : before R i j ∨ before R j i := by
  unfold before; omega

lemma third_spec {i j : ℕ} (hi : i ∈ colours f) (hj : j ∈ colours f) (hij : i ≠ j)
    (h : R i ⊆ R j ∨ Disjoint (R i) (R j)) :
    third R (i, j) ≠ ∅ ∧ third R (i, j) ≠ univ ∧
    ((f (third R (i, j)) = i ∧ f (third R (i, j) ∪ R i) = j) ∨
     (f (third R (i, j)) = j ∧ f (third R (i, j) ∪ R j) = i ∧ Disjoint (R i) (R j))) := by
  obtain ⟨hi0, hi1, hi2, hi3⟩ := hR i hi
  obtain ⟨hj0, hj1, hj2, hj3⟩ := hR j hj
  by_cases hs : R i ⊆ R j
  · obtain ⟨h1, h2⟩ := nested_colour hf hR hi hj hij hs
    have e : third R (i, j) = R j \ R i := ite_eq_left hs
    rw [e]
    refine ⟨h1, ?_, Or.inl ⟨h2, by rw [sdiff_union_of_subset hs, hj2]⟩⟩
    intro h'
    apply hj1; rw [eq_univ_iff_forall] at h' ⊢
    exact fun x => (mem_sdiff.1 (h' x)).1
  · have hd := h.resolve_left hs
    obtain ⟨h1, h2⟩ := disj_colour hf hR hi hj hij hd
    have e : third R (i, j) = (R i ∪ R j)ᶜ := ite_eq_right hs
    have e1 : (R i ∪ R j)ᶜ ∪ R i = (R j)ᶜ := by
      ext x
      rw [Finset.disjoint_left] at hd
      have := @hd x
      simp only [mem_union, mem_compl]; tauto
    have e2 : (R i ∪ R j)ᶜ ∪ R j = (R i)ᶜ := by
      ext x
      rw [Finset.disjoint_left] at hd
      have := @hd x
      simp only [mem_union, mem_compl]; tauto
    rw [e]
    refine ⟨h1, ?_, ?_⟩
    · intro h'
      rw [compl_eq_univ_iff] at h'
      exact hi0 (union_eq_empty.1 h').1
    · rcases h2 with h2 | h2
      · exact Or.inl ⟨h2, by rw [e1, hf.compl _ hj0 hj1, hj2]⟩
      · exact Or.inr ⟨h2, by rw [e2, hf.compl _ hi0 hi1, hi2], hd⟩

/-- The third part determines the pair. -/
lemma third_inj {q q' : ℕ × ℕ} (h1 : q.1 ∈ colours f) (h2 : q.2 ∈ colours f)
    (h1' : q'.1 ∈ colours f) (h2' : q'.2 ∈ colours f)
    (hb : before R q.1 q.2) (hb' : before R q'.1 q'.2)
    (hn : R q.1 ⊆ R q.2 ∨ Disjoint (R q.1) (R q.2))
    (hn' : R q'.1 ⊆ R q'.2 ∨ Disjoint (R q'.1) (R q'.2)) (h : third R q = third R q') : q = q' := by
  obtain ⟨i, j⟩ := q
  obtain ⟨i', j'⟩ := q'
  obtain ⟨-, -, ha⟩ := third_spec hf hR h1 h2 hb.ne hn
  obtain ⟨-, -, hb1⟩ := third_spec hf hR h1' h2' hb'.ne hn'
  simp only at *
  rw [h] at ha
  rcases ha with ⟨a1, a2⟩ | ⟨a1, a2, -⟩ <;> rcases hb1 with ⟨b1, b2⟩ | ⟨b1, b2, -⟩
  · have e : i = i' := a1.symm.trans b1
    subst e
    have e : j = j' := a2.symm.trans b2
    subst e; rfl
  · have e : i = j' := a1.symm.trans b1
    subst e
    have e : j = i' := a2.symm.trans b2
    subst e; exact absurd hb' hb.asymm
  · have e : j = i' := a1.symm.trans b1
    subst e
    have e : i = j' := a2.symm.trans b2
    subst e; exact absurd hb' hb.asymm
  · have e : j = j' := a1.symm.trans b1
    subst e
    have e : i = i' := a2.symm.trans b2
    subst e; rfl

/-- Sizes in a disjoint pair. -/
lemma disj_size {i j : ℕ} (hi : i ∈ colours f) (hj : j ∈ colours f) (hb : before R i j)
    (hd : Disjoint (R i) (R j)) : 2 * (R i).card + (R j).card ≤ Fintype.card W := by
  obtain ⟨h1, h2⟩ := disj_colour hf hR hi hj hb.ne hd
  have h3 : (R i ∪ R j)ᶜ ≠ univ := by
    intro h; rw [compl_eq_univ_iff] at h
    exact (hR i hi).1 (union_eq_empty.1 h).1
  have hle : (R i).card ≤ (R j).card := by unfold before at hb; omega
  have : (R i).card ≤ (R i ∪ R j)ᶜ.card := by
    rcases h2 with h | h
    · exact (hR i hi).2.2.2 _ h1 h3 h
    · exact hle.trans ((hR j hj).2.2.2 _ h1 h3 h)
  rw [card_compl, card_union_of_disjoint hd] at this
  have := rep_pos hR hi
  omega

/-- Sizes in a nested pair. -/
lemma nested_size {i j : ℕ} (hi : i ∈ colours f) (hj : j ∈ colours f) (hij : i ≠ j)
    (hs : R i ⊆ R j) : 2 * (R i).card ≤ (R j).card := by
  obtain ⟨h1, h2⟩ := nested_colour hf hR hi hj hij hs
  have h3 : R j \ R i ≠ univ := by
    intro h'
    apply (hR j hj).2.1; rw [eq_univ_iff_forall] at h' ⊢
    exact fun x => (mem_sdiff.1 (h' x)).1
  have := (hR i hi).2.2.2 _ h1 h3 h2
  rw [card_sdiff_of_subset hs] at this
  have := card_le_card hs
  omega

end

end ArStar
