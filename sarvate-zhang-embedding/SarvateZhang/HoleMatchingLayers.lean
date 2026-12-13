module

public import SarvateZhang.MatchingLayers
public import SarvateZhang.Cyclic

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

section
variable {A B : Type*} [AddCommGroup A]

/-- Retire a symmetric set of points from a midpoint matching and join
them to the corresponding labels in the hole. -/
noncomputable def holePartner (offset : B ↪ A) (c : A) : A ⊕ B → A ⊕ B :=
  fun x => match x with
  | .inr b => .inl (c + offset b)
  | .inl a =>
    open Classical in
    if h : ∃ b, offset b = a - c then .inr (Classical.choose h)
    else .inl (c + c - a)

private theorem holePartner_inl_inr (offset : B ↪ A) (c a : A) (b : B) :
    holePartner offset c (.inl a) = .inr b ↔ offset b = a - c := by
  classical
  unfold holePartner
  dsimp only
  split
  · rename_i h
    rw [Sum.inr.injEq]
    exact ⟨fun he => he ▸ Classical.choose_spec h,
      fun he => offset.injective ((Classical.choose_spec h).trans he.symm)⟩
  · rename_i h
    exact ⟨(by intro he; cases he), fun he => (h ⟨b, he⟩).elim⟩

private theorem holePartner_inl_inl (offset : B ↪ A) (c a y : A) :
    holePartner offset c (.inl a) = .inl y ↔
      a - c ∉ Set.range offset ∧ c + c - a = y := by
  classical
  unfold holePartner
  dsimp only
  split
  · rename_i h
    exact ⟨(by intro he; cases he), fun he => (he.1 h).elim⟩
  · rename_i h
    exact ⟨fun he => ⟨h, Sum.inl.inj he⟩, fun he => congrArg Sum.inl he.2⟩

private theorem holePartner_involutive (offset : B ↪ A)
    (hneg : ∀ b, -offset b ∈ Set.range offset) (c : A) :
    Function.Involutive (holePartner offset c) := by
  intro x
  rcases x with a | b
  · cases h : holePartner offset c (.inl a) with
    | inl y =>
      obtain ⟨hr, hy⟩ := (holePartner_inl_inl offset c a y).mp h
      apply (holePartner_inl_inl offset c y a).mpr
      refine ⟨?_, by rw [← hy]; abel⟩
      rintro ⟨b, hb⟩
      have hnb := hneg b
      have he : -(y - c) = a - c := by rw [← hy]; abel
      rw [hb, he] at hnb
      exact hr hnb
    | inr b =>
      have hb := (holePartner_inl_inr offset c a b).mp h
      change Sum.inl (c + offset b) = Sum.inl a
      rw [hb]
      congr 1
      abel
  · change holePartner offset c (.inl (c + offset b)) = .inr b
    apply (holePartner_inl_inr offset c _ _).mpr
    abel

private theorem holePartner_ne (offset : B ↪ A)
    (hzero : (0 : A) ∈ Set.range offset)
    (hd : Function.Injective (fun x : A => x + x)) (c : A) (x : A ⊕ B) :
    holePartner offset c x ≠ x := by
  rcases x with a | b
  · intro h
    obtain ⟨ha, he⟩ := (holePartner_inl_inl offset c a a).mp h
    have hc : c = a := hd (by calc c + c = (c + c - a) + a := by abel
                                    _ = a + a := by rw [he])
    exact ha (by simpa [hc] using hzero)
  · intro h
    exact nomatch h

variable [Fintype A] [DecidableEq A] [DecidableEq B]

private theorem sum_holePartner_finite (offset : B ↪ A)
    (hd : Function.Bijective (fun x : A => x + x)) (x y : A) :
    (∑ c : A, (if holePartner offset c (.inl x) = .inl y then 1 else 0 : ℕ)) =
      if x - y ∈ Set.range (fun b => offset b + offset b) then 0 else 1 := by
  classical
  obtain ⟨c, hc⟩ := hd.2 (x + y)
  change c + c = x + y at hc
  have hdiff : (x - c) + (x - c) = x - y := by
    calc
      (x - c) + (x - c) = x + x - (c + c) := by abel
      _ = _ := by rw [hc]; abel
  have hret : x - c ∈ Set.range offset ↔ x - y ∈ Set.range (fun b => offset b + offset b) := by
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨b, ?_⟩
      change offset b + offset b = x - y
      rw [hb, hdiff]
    · rintro ⟨b, hb⟩
      exact ⟨b, hd.1 (hb.trans hdiff.symm)⟩
  have hiff (i : A) : holePartner offset i (.inl x) = .inl y ↔
      i = c ∧ x - c ∉ Set.range offset := by
    rw [holePartner_inl_inl]
    constructor
    · rintro ⟨hn, hi⟩
      have hi' : i + i = x + y := calc
        _ = x + (i + i - x) := by abel
        _ = _ := by rw [hi]
      have he := hd.1 (hi'.trans hc.symm)
      exact ⟨he, by simpa [he] using hn⟩
    · rintro ⟨rfl, hn⟩
      exact ⟨hn, by rw [hc]; abel⟩
  rw [← hret]
  by_cases hh : x - c ∈ Set.range offset
  · simp [hiff, hh]
  · simp [hiff, hh]

private theorem sum_holePartner_mixed (offset : B ↪ A) (x : A) (b : B) :
    (∑ c : A, (if holePartner offset c (.inl x) = .inr b then 1 else 0 : ℕ)) = 1 := by
  classical
  have hiff (i : A) : holePartner offset i (.inl x) = .inr b ↔ i = x - offset b := by
    rw [holePartner_inl_inr]
    constructor <;> intro h
    · rw [h]
      abel
    · rw [h]
      abel
  simp [hiff]

/-- A layer of reduced round-robin matchings with a triangle leave on the
retired difference classes and the hole. -/
theorem newPairPartition_of_symmetric_offsets [Fintype B]
    {s : ℕ} (hcard : Fintype.card A + Fintype.card B = s) (hs : s % 2 = 0)
    (offset : B ↪ A) (hzero : (0 : A) ∈ Set.range offset)
    (hneg : ∀ b, -offset b ∈ Set.range offset)
    (hd : Function.Bijective (fun x : A => x + x))
    (T : Blocks (A ⊕ B)) (hT : IsTripleSystem T)
    (hfinite : ∀ {x y : A}, x ≠ y →
      pairMultiplicity T (.inl x) (.inl y) =
        if x - y ∈ Set.range (fun b => offset b + offset b) then 1 else 0)
    (hmixed : ∀ x : A, ∀ b : B, pairMultiplicity T (.inl x) (.inr b) = 0)
    (hhole : ∀ {x y : B}, x ≠ y → pairMultiplicity T (.inr x) (.inr y) = 1) :
    NewPairPartition 1 s (Fintype.card A) (· = .matching) := by
  classical
  let e : (A ⊕ B) ≃ Fin s := Fintype.equivOfCardEq (by simpa using hcard)
  let f : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let p (i : Fin (Fintype.card A)) (x : Fin s) : Fin s :=
    e (holePartner offset (f.symm i) (e.symm x))
  refine matchingPartition_with_triangles hs p ?_ ?_ (T.map (Finset.map e.toEmbedding))
    ((isTripleSystem_map e.toEmbedding T).mpr hT) ?_
  · intro i x hi
    exact holePartner_ne offset hzero hd.1 _ _ (by simpa [p] using congrArg e.symm hi)
  · intro i x
    simp only [p, Equiv.symm_apply_apply]
    rw [holePartner_involutive offset hneg (f.symm i) (e.symm x), Equiv.apply_symm_apply]
  · intro x y hxy
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    have hne : x ≠ y := fun h => hxy (congrArg e h)
    change (∑ i, (if p i (e x) = e y then 1 else 0 : ℕ)) +
      pairMultiplicity (T.map (Finset.map e.toEmbedding)) (e.toEmbedding x) (e.toEmbedding y) = 1
    rw [pairMultiplicity_map]
    simp only [p, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
    rw [← Equiv.sum_comp f]
    simp only [Equiv.symm_apply_apply]
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        have hxy : x ≠ y := fun h => hne (congrArg Sum.inl h)
        rw [sum_holePartner_finite offset hd, hfinite hxy]
        split <;> decide
      | inr y => rw [sum_holePartner_mixed, hmixed]
    | inr x =>
      cases y with
      | inl y =>
        have hiff (c : A) : holePartner offset c (.inr x) = .inl y ↔
            holePartner offset c (.inl y) = .inr x :=
          ⟨fun h => h ▸ holePartner_involutive offset hneg c (.inr x),
            fun h => h ▸ holePartner_involutive offset hneg c (.inl y)⟩
        simp only [hiff, pairMultiplicity_comm T (Sum.inr x), hmixed, add_zero]
        exact sum_holePartner_mixed offset y x
      | inr y =>
        rw [hhole (fun h => hne (congrArg Sum.inr h))]
        simp [holePartner]

#print axioms newPairPartition_of_symmetric_offsets

end

end SarvateZhang
