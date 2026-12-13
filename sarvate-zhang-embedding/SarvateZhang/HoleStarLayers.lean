module

public import SarvateZhang.HoleMatchingLayers
import all SarvateZhang.HoleMatchingLayers

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

/-- Widen the edge at the midpoint into a star by replacing its hole
endpoint with three leaves. The other hole labels remain matched. -/
theorem starAllocations_of_symmetric_offsets
    {A B : Type*} [AddCommGroup A] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {s : ℕ} (hsize : 4 ≤ s) (hs : s % 2 = 0)
    (e : (A ⊕ (Fin 3 ⊕ B)) ≃ Fin s)
    (offset : Option B ↪ A) (hzero : offset none = 0)
    (hneg : ∀ b, -offset b ∈ Set.range offset)
    (hd : Function.Bijective (fun x : A => x + x)) :
    ∃ M : A → Alloc s,
      (∀ c, (M c).shape = .star ∧ (M c).Valid) ∧
      (∀ {x y : A}, x ≠ y → (∑ c, (M c).mult (e (.inl x)) (e (.inl y))) =
        if x - y ∈ Set.range (fun b => offset b + offset b) then 0 else 1) ∧
      (∀ (x : A) (b : Fin 3 ⊕ B), (∑ c, (M c).mult (e (.inl x)) (e (.inr b))) = 1) ∧
      (∀ (a b : Fin 3 ⊕ B), (∑ c, (M c).mult (e (.inr a)) (e (.inr b))) = 0) := by
  classical
  let j : A ⊕ Option B → A ⊕ (Fin 3 ⊕ B)
    | .inl x => .inl x
    | .inr none => .inr (.inl 0)
    | .inr (some x) => .inr (.inr x)
  let r : A ⊕ (Fin 3 ⊕ B) → A ⊕ Option B
    | .inl x => .inl x
    | .inr (.inl _) => .inr none
    | .inr (.inr x) => .inr (some x)
  have hrj (x : A ⊕ Option B) : r (j x) = x := by
    rcases x with x | (x | x) <;> rfl
  let H (c : A) : Fin 4 ↪ Fin s :=
    ⟨fun i => e (Fin.cases (.inl c) (fun a => .inr (.inl a)) i), by
      intro x y h
      have he := e.injective h
      revert he
      cases x using Fin.cases <;> cases y using Fin.cases <;> simp⟩
  have hH0 (c : A) : H c 0 = e (.inl c) := rfl
  have hHs (c : A) (i : Fin 3) : H c i.succ = e (.inr (.inl i)) := rfl
  have hfirst (c x : A) : e (.inl x) ∉ Set.range (H c) ↔ x ≠ c := by
    constructor
    · intro h e'
      exact h ⟨0, by rw [hH0, e']⟩
    · intro h
      rintro ⟨i, hi⟩
      cases i using Fin.cases with
      | zero => exact h (Sum.inl.inj (e.injective hi)).symm
      | succ i => exact Sum.inr_ne_inl (e.injective hi)
  have hlast (c : A) (x : B) : e (.inr (.inr x)) ∉ Set.range (H c) := by
    rintro ⟨i, hi⟩
    cases i using Fin.cases with
    | zero => exact Sum.inl_ne_inr (e.injective hi)
    | succ i => exact Sum.inl_ne_inr (Sum.inr.inj (e.injective hi))
  let p (c : A) (x : Fin s) := e (j (holePartner offset c (r (e.symm x))))
  have hmid (c : A) : holePartner offset c (.inr none) = .inl c := by
    change Sum.inl (c + offset none) = .inl c
    rw [hzero, add_zero]
  have hmid' (c : A) : holePartner offset c (.inl c) = .inr none :=
    (congrArg (holePartner offset c) (hmid c)).symm.trans
      (holePartner_involutive offset hneg c (.inr none))
  have havoid (c : A) (x : A ⊕ (Fin 3 ⊕ B)) (hx : e x ∉ Set.range (H c)) :
      r x ≠ .inl c ∧ r x ≠ .inr none ∧ j (r x) = x := by
    rcases x with x | (i | x)
    · exact ⟨fun he => (hfirst c x).mp hx (Sum.inl.inj he), Sum.inl_ne_inr, rfl⟩
    · exact (hx ⟨i.succ, hHs _ _⟩).elim
    · exact ⟨Sum.inr_ne_inl, by simp [r], rfl⟩
  have hp (c : A) (x : Fin s) (hx : x ∉ Set.range (H c)) :
      p c x ∉ Set.range (H c) ∧ p c x ≠ x ∧ p c (p c x) = x := by
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨hc, hn, hj⟩ := havoid c x hx
    have hi := holePartner_involutive offset hneg c
    have ha : holePartner offset c (r x) ≠ .inl c := by
      rw [← hmid c]
      exact fun he => hn (hi.injective he)
    have hb : holePartner offset c (r x) ≠ .inr none := by
      rw [← hmid' c]
      exact fun he => hc (hi.injective he)
    simp only [p, Equiv.symm_apply_apply]
    refine ⟨?_, ?_, by rw [hrj, hi, hj]⟩
    · rcases hv : holePartner offset c (r x) with y | (y | y)
      · exact (hfirst c y).mpr (fun h => ha (hv.trans (congrArg Sum.inl h)))
      · exact (hb hv).elim
      · exact hlast c y
    · intro he
      have he' := congrArg r (e.injective he)
      rw [hrj] at he'
      exact holePartner_ne offset ⟨none, hzero⟩ hd.1 _ _ he'
  choose M hM using fun c => Alloc.exists_of_partner .star ⟨hs, hsize⟩ (H c) (p c) (hp c)
  have hleaf (i j : Fin 3) : Shape.star.mult i.succ.val j.succ.val = 0 := by
    revert i j
    decide +kernel
  have hedge (i : Fin 3) : Shape.star.mult 0 i.succ.val = 1 := by
    revert i
    decide +kernel
  have hpair (c : A) (x y : A ⊕ (Fin 3 ⊕ B)) (hx : e x ∉ Set.range (H c))
      (hy : j (r y) = y) :
      (M c).mult (e x) (e y) = if holePartner offset c (r x) = r y then 1 else 0 := by
    rw [(hM c).2.2.2 _ hx]
    simp only [p, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
    exact if_congr ⟨fun he => by rw [← he, hrj], fun he => by rw [he, hy]⟩ rfl rfl
  have hff (c x y : A) (hxy : x ≠ y) :
      (M c).mult (e (.inl x)) (e (.inl y)) =
        if holePartner offset c (.inl x) = .inl y then 1 else 0 := by
    by_cases hx : x = c
    · subst x
      rw [hmid', ite_eq_right Sum.inr_ne_inl, Alloc.mult_comm,
        hpair c (.inl y) (.inl c) ((hfirst _ _).mpr hxy.symm) rfl]
      have hi := (holePartner_involutive offset hneg c).injective
      have hn : holePartner offset c (.inl y) ≠ .inl c := by
        rw [← hmid c]
        exact fun he => Sum.inl_ne_inr (hi he)
      exact ite_eq_right hn
    · exact hpair c (.inl x) (.inl y) ((hfirst _ _).mpr hx) rfl
  have hfc (c x : A) (i : Fin 3) :
      (M c).mult (e (.inl x)) (e (.inr (.inl i))) = if x = c then 1 else 0 := by
    by_cases hx : x = c
    · subst x
      rw [← hH0, ← hHs, ite_eq_left rfl]
      exact ((hM c).2.2.1 (0 : Fin 4) i.succ).trans (hedge i)
    · rw [(hM c).2.2.2 _ ((hfirst _ _).mpr hx), ite_eq_right hx]
      simp only [p, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
      have hn : holePartner offset c (.inl x) ≠ .inr none := by
        rw [← hmid' c]
        exact fun he => hx (Sum.inl.inj ((holePartner_involutive offset hneg c).injective he))
      rcases he : holePartner offset c (.inl x) with y | (y | y)
      · simp [j]
      · exact (hn he).elim
      · simp [j]
  have hfb (c x : A) (y : B) :
      (M c).mult (e (.inl x)) (e (.inr (.inr y))) =
        if holePartner offset c (.inl x) = .inr (some y) then 1 else 0 := by
    by_cases hx : x = c
    · subst x
      rw [hmid', ite_eq_right (by simp), Alloc.mult_comm,
        hpair c (.inr (.inr y)) (.inl c) (hlast _ _) rfl]
      change (if Sum.inl (c + offset (some y)) = Sum.inl c then 1 else 0) = 0
      have hn : offset (some y) ≠ 0 := fun h => by simpa using offset.injective (h.trans hzero.symm)
      simp [hn]
    · exact hpair c (.inl x) (.inr (.inr y)) ((hfirst _ _).mpr hx) rfl
  have hhh (c : A) (x y : Fin 3 ⊕ B) :
      (M c).mult (e (.inr x)) (e (.inr y)) = 0 := by
    rcases x with x | x <;> rcases y with y | y
    · rw [← hHs, ← hHs]
      exact ((hM c).2.2.1 x.succ y.succ).trans (hleaf x y)
    · rw [Alloc.mult_comm, (hM c).2.2.2 _ (hlast c y)]
      simp [p, r, j, holePartner]
    · rw [(hM c).2.2.2 _ (hlast c x)]
      simp [p, r, j, holePartner]
    · rw [hpair c _ _ (hlast c x) rfl]
      simp [r, holePartner]
  refine ⟨M, fun c => ⟨(hM c).1, (hM c).2.1⟩, ?_, ?_, ?_⟩
  · intro x y hxy
    simp only [hff _ _ _ hxy]
    by_cases h : x - y ∈ Set.range (fun b => offset b + offset b) <;>
      simpa [h] using sum_holePartner_finite offset hd x y
  · intro a b
    rcases b with b | b
    · simp [hfc]
    · simp only [hfb]
      exact sum_holePartner_mixed offset a (some b)
  · intro a b
    simp [hhh]

/-- A triangle packing on the retired differences and the hole completes
the star layer. -/
theorem starPartition_of_symmetric_offsets
    {A B : Type*} [AddCommGroup A] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {s : ℕ} (hcard : Fintype.card A + (3 + Fintype.card B) = s) (hs : s % 2 = 0)
    (offset : Option B ↪ A) (hzero : offset none = 0)
    (hneg : ∀ b, -offset b ∈ Set.range offset)
    (hd : Function.Bijective (fun x : A => x + x))
    (T : Blocks (A ⊕ (Fin 3 ⊕ B))) (hT : IsTripleSystem T)
    (hfinite : ∀ {x y : A}, x ≠ y →
      pairMultiplicity T (.inl x) (.inl y) =
        if x - y ∈ Set.range (fun b => offset b + offset b) then 1 else 0)
    (hmixed : ∀ x : A, ∀ b : Fin 3 ⊕ B, pairMultiplicity T (.inl x) (.inr b) = 0)
    (hhole : ∀ {x y : Fin 3 ⊕ B}, x ≠ y → pairMultiplicity T (.inr x) (.inr y) = 1) :
    NewPairPartition 1 s (Fintype.card A) (· = .star) := by
  classical
  let e : (A ⊕ (Fin 3 ⊕ B)) ≃ Fin s := Fintype.equivOfCardEq (by simpa using hcard)
  have hsize : 4 ≤ s := by have := Fintype.card_pos (α := A); omega
  obtain ⟨M, hM, hff, hfm, hhh⟩ :=
    starAllocations_of_symmetric_offsets hsize hs e offset hzero hneg hd
  let U : Multiset (Alloc s) := (Finset.univ : Finset A).val.map M
  refine ⟨U, T.map (Finset.map e.toEmbedding), by simp [U], ?_, ?_,
    (isTripleSystem_map _ _).mpr hT, ?_⟩
  · intro a ha
    obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp ha
    exact (hM c).1
  · intro a ha
    obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp ha
    exact (hM c).2
  · intro x y hxy
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    have hne : x ≠ y := fun h => hxy (congrArg e h)
    simp only [U, Multiset.map_map, Function.comp_def]
    change (∑ c : A, (M c).mult (e x) (e y)) +
      pairMultiplicity (T.map (Finset.map e.toEmbedding)) (e.toEmbedding x) (e.toEmbedding y) = 1
    rw [pairMultiplicity_map]
    rcases x with x | x <;> rcases y with y | y
    · have hn : x ≠ y := fun h => hne (congrArg Sum.inl h)
      rw [hff hn, hfinite hn]
      split <;> decide
    · rw [hfm, hmixed]
    · simp only [Alloc.mult_comm _ (e (.inr x)), pairMultiplicity_comm T (Sum.inr x), hmixed, add_zero]
      exact hfm y x
    · rw [hhole (fun h => hne (congrArg Sum.inr h)), hhh]

#print axioms starPartition_of_symmetric_offsets

end SarvateZhang
