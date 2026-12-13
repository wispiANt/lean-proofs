module

public import SarvateZhang.ThreeGroups
public import SarvateZhang.ConsLocal

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# One-hole designs with a hole of order 5 mod 6

A 3-GDD of type `1^t w^1` at index one (singleton groups plus one hole of size `w`) for every
`w ≡ 5 (mod 6)`, `t ≡ 0 (mod 6)`, `w + 1 ≤ t`. This generalises the eleven-hole construction of
`ThreeGroups` (`w = 11`). On `ZMod (6*k)`, `r = (6*k - 1 - w)/6` reflected starters cover `3*r`
distances; the remaining `3*(k-r) - 1` short distances and the antipode split into `w` perfect
matchings, each attached to one hole point. Helpers private to `ThreeGroups` are copied under
`h5` names.
-/

@[expose] public section

namespace SarvateZhang

private theorem h5Relabel {V W : Type*} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (B : Blocks V) (x y : W) :
    pairMultiplicity (B.map (Finset.map e.toEmbedding)) x y =
      pairMultiplicity B (e.symm x) (e.symm y) := by
  simpa using pairMultiplicity_map e.toEmbedding B (e.symm x) (e.symm y)

private def h5Block {t w : ℕ} (i : Fin w) (f : Fin t → Fin t) (z : Fin t) :
    Finset (Fin t ⊕ Fin w) := {.inl z, .inl (f z), .inr i}

private def h5Attach {t w : ℕ} (i : Fin w) (f : Fin t → Fin t) :
    Blocks (Fin t ⊕ Fin w) :=
  (Finset.univ.filter (fun z => z < f z)).val.map (h5Block i f)

private theorem h5Attach_triples {t w : ℕ} (i : Fin w) (f : Fin t → Fin t) :
    IsTripleSystem (h5Attach i f) := by
  apply isTripleSystem_iff_mem.mpr
  intro S hS
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hS
  change z ∈ Finset.univ.filter (fun a => a < f a) at hz
  have hlt := (Finset.mem_filter.mp hz).2
  simp [h5Block, ne_of_lt hlt]

private theorem h5MatchingRep {t : ℕ} (f : Fin t → Fin t)
    (hf : Function.Involutive f) (hn : ∀ z, f z ≠ z) (x : Fin t) :
    ∃! z, z < f z ∧ (x = z ∨ x = f z) := by
  by_cases hl : x < f x
  · refine ⟨x, ⟨hl, Or.inl rfl⟩, fun z ⟨hz, he⟩ => ?_⟩
    rcases he with rfl | he
    · rfl
    · rw [he, hf] at hl
      exact (not_lt_of_ge hz.le hl).elim
  · have hl' : f x < x := lt_of_le_of_ne (le_of_not_gt hl) (hn x)
    refine ⟨f x, ⟨by rwa [hf], Or.inr (hf x).symm⟩, fun z ⟨hz, he⟩ => ?_⟩
    rcases he with rfl | he
    · exact (hl hz).elim
    · rw [he, hf]

private theorem h5Attach_count {t w : ℕ} (i : Fin w) (f : Fin t → Fin t)
    (hf : Function.Involutive f) (hn : ∀ z, f z ≠ z)
    (x y : Fin t ⊕ Fin w) (hxy : x ≠ y) :
    pairMultiplicity (h5Attach i f) x y =
      match x, y with
      | .inl x, .inl y => if f x = y then 1 else 0
      | .inl _, .inr h | .inr h, .inl _ => if h = i then 1 else 0
      | .inr _, .inr _ => 0 := by
  unfold pairMultiplicity h5Attach
  rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val]
  have cardCount (P : Fin t → Prop) [DecidablePred P] (m : ℕ) (hm : m = 0 ∨ m = 1)
      (he : ∀ z, (x ∈ h5Block i f z ∧ y ∈ h5Block i f z) ↔ P z)
      (h1 : m = 1 → ∃! z, z < f z ∧ P z)
      (h0 : m = 0 → ∀ z, ¬ (z < f z ∧ P z)) :
      ((Finset.univ.filter (fun z => z < f z)).filter
        ((fun b => x ∈ b ∧ y ∈ b) ∘ h5Block i f)).card = m := by
    rcases hm with rfl | rfl
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      simpa [Finset.mem_filter, Function.comp_def, he] using h0 rfl
    · rw [Finset.card_eq_one_iff_existsUnique]
      simpa [Finset.mem_filter, Function.comp_def, he] using h1 rfl
  cases x with
  | inl x =>
    cases y with
    | inr j =>
      by_cases hj : j = i
      · subst j
        simp only [ite_eq_left rfl, ite_true]
        apply cardCount (fun z => x = z ∨ x = f z) 1 (Or.inr rfl)
        · intro z; simp [h5Block]
        · exact fun _ => h5MatchingRep f hf hn x
        · simp
      · simp only [hj, ite_false, ite_true]
        apply cardCount (fun _ => False) 0 (Or.inl rfl)
        · intro z; simp [h5Block, hj]
        · simp
        · simp
    | inl y =>
      have hneq : x ≠ y := fun h => hxy (congrArg Sum.inl h)
      have he (z : Fin t) : (Sum.inl x ∈ h5Block i f z ∧
          Sum.inl y ∈ h5Block i f z) ↔ (x = z ∨ x = f z) ∧ f x = y := by
        simp only [h5Block, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
          Sum.inl_ne_inr, or_false]
        constructor
        · rintro ⟨hx | hx, hy | hy⟩
          · exact (hneq (hx.trans hy.symm)).elim
          · exact ⟨Or.inl hx, by rw [hx, hy]⟩
          · exact ⟨Or.inr hx, by rw [hx, hf, hy]⟩
          · exact (hneq (hx.trans hy.symm)).elim
        · rintro ⟨hx | hx, hy⟩
          · exact ⟨Or.inl hx, Or.inr (by rw [← hx, hy])⟩
          · exact ⟨Or.inr hx, Or.inl (by rw [← hy, hx, hf])⟩
      by_cases h : f x = y
      · simp only [h, ite_eq_left rfl]
        apply cardCount (fun z => x = z ∨ x = f z) 1 (Or.inr rfl)
        · intro z; simpa [h] using he z
        · exact fun _ => h5MatchingRep f hf hn x
        · simp
      · simp only [h, ite_false, ite_true]
        apply cardCount (fun _ => False) 0 (Or.inl rfl)
        · intro z; simpa [h] using he z
        · simp
        · simp
  | inr i' =>
    cases y with
    | inl y =>
      by_cases hi : i' = i
      · subst i'
        simp only [ite_eq_left rfl, ite_true]
        apply cardCount (fun z => y = z ∨ y = f z) 1 (Or.inr rfl)
        · intro z; simp [h5Block]
        · exact fun _ => h5MatchingRep f hf hn y
        · simp
      · simp only [hi, ite_false, ite_true]
        apply cardCount (fun _ => False) 0 (Or.inl rfl)
        · intro z; simp [h5Block, hi]
        · simp
        · simp
    | inr j =>
      have hneq : i' ≠ j := fun h => hxy (congrArg Sum.inr h)
      apply cardCount (fun _ => False) 0 (Or.inl rfl)
      · intro z
        simp only [h5Block, Finset.mem_insert, Finset.mem_singleton, Sum.inr_ne_inl,
          Sum.inr.injEq, false_or, iff_false]
        rintro ⟨h1, h2⟩
        exact hneq (h1.trans h2.symm)
      · simp
      · simp

/-- Convert an outside triangle packing and `w` remaining one-factors into a one-hole design. -/
theorem holeOfMatchings {t w : ℕ} (T : Blocks (Fin t)) (hT : IsTripleSystem T)
    (f : Fin w → Fin t → Fin t) (hf : ∀ i, Function.Involutive (f i))
    (hn : ∀ i z, f i z ≠ z)
    (hcover : ∀ x y, x ≠ y → pairMultiplicity T x y +
      ∑ i, (if f i x = y then 1 else 0) = 1) :
    ∃ G : Blocks (Fin t ⊕ Fin w), IsSingletonHoleGDD (t := t) (w := w) G := by
  classical
  let D (s : Finset (Fin w)) := ∑ i ∈ s, h5Attach i (f i)
  have htr (s : Finset (Fin w)) : IsTripleSystem (D s) := by
    induction s using Finset.induction_on with
    | empty => simp [D, IsTripleSystem]
    | @insert a s ha ih =>
      rw [show D (insert a s) = h5Attach a (f a) + D s from Finset.sum_insert ha]
      exact (h5Attach_triples _ _).add ih
  have hcount (s : Finset (Fin w)) (x y : Fin t ⊕ Fin w) :
      pairMultiplicity (D s) x y = ∑ i ∈ s, pairMultiplicity (h5Attach i (f i)) x y := by
    induction s using Finset.induction_on with
    | empty => simp [D, pairMultiplicity]
    | @insert a s ha ih =>
      rw [show D (insert a s) = h5Attach a (f a) + D s from Finset.sum_insert ha,
        pairMultiplicity_add, ih, Finset.sum_insert ha]
  let A := T.map (Finset.map (Function.Embedding.inl : Fin t ↪ Fin t ⊕ Fin w))
  refine ⟨A + D Finset.univ, ((isTripleSystem_map _ _).2 hT).add (htr _), ?_⟩
  intro x y hxy
  rw [pairMultiplicity_add, hcount]
  simp only [h5Attach_count _ _ (hf _) (hn _) _ _ hxy]
  have notOld (z : Fin w) : (Sum.inr z : Fin t ⊕ Fin w) ∉
      Set.range (Function.Embedding.inl : Fin t ↪ Fin t ⊕ Fin w) := by
    rintro ⟨u, hu⟩
    cases hu
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      change pairMultiplicity (T.map (Finset.map Function.Embedding.inl))
        (Function.Embedding.inl x) (Function.Embedding.inl y) + _ = _
      rw [pairMultiplicity_map]
      exact hcover x y (fun h => hxy (congrArg Sum.inl h))
    | inr y =>
      rw [pairMultiplicity_comm A, show pairMultiplicity A (.inr y) (.inl x) = 0 from
        pairMultiplicity_map_of_not_mem_range _ _ (notOld y) _]
      simp
  | inr x =>
    rw [show pairMultiplicity A (.inr x) y = 0 from
      pairMultiplicity_map_of_not_mem_range _ _ (notOld x) _]
    cases y <;> simp


section Development

variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V] [AddCommGroup V]

private def h5Starter (a b : I → V) (p : I × V) : Finset V :=
  {p.2, p.2 + a p.1, p.2 + b p.1}

private def h5Ends (a b : I → V) (i : I) : Option Bool → V × V
  | none => (0, a i)
  | some false => (a i, b i)
  | some true => (0, b i)

private def h5Diff (a b : I → V) (p : I × Option Bool) : V :=
  (h5Ends a b p.1 p.2).2 - (h5Ends a b p.1 p.2).1

private theorem h5StarterPair {a b : I → V} {i : I} {z x y : V} (hxy : x ≠ y) :
    (x ∈ h5Starter a b (i,z) ∧ y ∈ h5Starter a b (i,z)) ↔
      ∃ j, let (l,r) := h5Ends a b i j
           (x = z+l ∧ y = z+r) ∨ (y = z+l ∧ x = z+r) := by
  constructor
  · simp only [h5Starter, Finset.mem_insert, Finset.mem_singleton]
    rintro ⟨hx | hx | hx, hy | hy | hy⟩
    · exact (hxy (hx.trans hy.symm)).elim
    · exact ⟨none, Or.inl ⟨by simpa [h5Ends] using hx, hy⟩⟩
    · exact ⟨some true, Or.inl ⟨by simpa [h5Ends] using hx, hy⟩⟩
    · exact ⟨none, Or.inr ⟨by simpa [h5Ends] using hy, hx⟩⟩
    · exact (hxy (hx.trans hy.symm)).elim
    · exact ⟨some false, Or.inl ⟨hx, hy⟩⟩
    · exact ⟨some true, Or.inr ⟨by simpa [h5Ends] using hy, hx⟩⟩
    · exact ⟨some false, Or.inr ⟨hy, hx⟩⟩
    · exact (hxy (hx.trans hy.symm)).elim
  · rintro ⟨(_ | (_|_)), h⟩ <;> simp [h5Ends] at h <;>
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [h5Starter]

/-- Developing a family of starters with distinct unsigned differences gives exact cyclic pair counts. -/
private theorem h5Develops (a b : I → V)
    (hi : Function.Injective (h5Diff a b))
    (hn : ∀ p q, h5Diff a b p ≠ -(h5Diff a b q)) :
    ∃ T : Blocks V, IsTripleSystem T ∧ ∀ x y, x ≠ y →
      pairMultiplicity T x y = if ∃ p, h5Diff a b p = y-x ∨ h5Diff a b p = x-y then 1 else 0 := by
  classical
  refine ⟨Finset.univ.val.map (h5Starter a b), ?_, ?_⟩
  · apply isTripleSystem_iff_mem.mpr
    intro S hS
    obtain ⟨⟨i,z⟩, _, rfl⟩ := Multiset.mem_map.mp hS
    have hz (j : Option Bool) : h5Diff a b (i,j) ≠ 0 := by
      intro he
      exact hn (i,j) (i,j) (by simp [he])
    have h1 : a i ≠ 0 := by simpa [h5Diff, h5Ends] using hz none
    have h2 : b i ≠ 0 := by simpa [h5Diff, h5Ends] using hz (some true)
    have h3 : b i ≠ a i := by simpa [h5Diff, h5Ends, sub_eq_zero] using hz (some false)
    have e1 : z ≠ z + a i := by intro e; exact h1 (by simpa using (add_left_cancel (show z + a i = z + 0 by simpa using e.symm)))
    have e2 : z ≠ z + b i := by intro e; exact h2 (by simpa using (add_left_cancel (show z + b i = z + 0 by simpa using e.symm)))
    have e3 : z + a i ≠ z + b i := fun e => h3 (add_left_cancel e).symm
    simp [h5Starter, e1, e2, e3]
  intro x y hxy
  unfold pairMultiplicity
  rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val]
  let hit (p : I × V) := x ∈ h5Starter a b p ∧ y ∈ h5Starter a b p
  change (Finset.univ.filter hit).card = _
  have hitRole (i : I) (z : V) : hit (i,z) ↔ ∃ j,
      (h5Diff a b (i,j) = y-x ∧ z = x - (h5Ends a b i j).1) ∨
      (h5Diff a b (i,j) = x-y ∧ z = y - (h5Ends a b i j).1) := by
    rw [show hit (i,z) ↔ _ from h5StarterPair hxy]
    apply exists_congr
    intro j
    let l := (h5Ends a b i j).1
    let r := (h5Ends a b i j).2
    change ((x = z+l ∧ y = z+r) ∨ (y = z+l ∧ x = z+r)) ↔
      ((r-l = y-x ∧ z = x-l) ∨ (r-l = x-y ∧ z = y-l))
    have cancel {l r u v : V} (h : r-l = v-u) : u-l+r = v := by
      calc
        u-l+r = u+(r-l) := by abel
        _ = u+(v-u) := by rw [h]
        _ = v := by abel
    constructor
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · left; constructor <;> abel
      · right; constructor <;> abel
    · rintro (⟨h,rfl⟩ | ⟨h,rfl⟩)
      · exact Or.inl ⟨by abel, (cancel h).symm⟩
      · exact Or.inr ⟨by abel, (cancel h).symm⟩
  by_cases h : ∃ p, h5Diff a b p = y-x ∨ h5Diff a b p = x-y
  · rw [ite_eq_left h, Finset.card_eq_one_iff_existsUnique]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨⟨i,j⟩, h | h⟩ := h
    · refine ⟨(i, x - (h5Ends a b i j).1), (hitRole _ _).2 ⟨j, Or.inl ⟨h,rfl⟩⟩, ?_⟩
      rintro ⟨i',z'⟩ h'
      obtain ⟨j', ⟨he,hz⟩ | ⟨he,hz⟩⟩ := (hitRole _ _).1 h'
      · have e := hi (he.trans h.symm)
        cases e
        rw [hz]
      · exact (hn (i,j) (i',j') (by rw [h, he, neg_sub])).elim
    · refine ⟨(i, y - (h5Ends a b i j).1), (hitRole _ _).2 ⟨j, Or.inr ⟨h,rfl⟩⟩, ?_⟩
      rintro ⟨i',z'⟩ h'
      obtain ⟨j', ⟨he,hz⟩ | ⟨he,hz⟩⟩ := (hitRole _ _).1 h'
      · exact (hn (i,j) (i',j') (by rw [h, he, neg_sub])).elim
      · have e := hi (he.trans h.symm)
        cases e
        rw [hz]
  · rw [ite_eq_right h, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨i,z⟩ hz
    obtain ⟨j, ⟨he,_⟩ | ⟨he,_⟩⟩ := (hitRole _ _).1 hz
    · exact h ⟨(i,j), Or.inl he⟩
    · exact h ⟨(i,j), Or.inr he⟩

end Development

private def h5Role : Option Bool → Fin 3
  | none => 0
  | some false => 1
  | some true => 2

private theorem h5Role_bijective : Function.Bijective h5Role := by
  constructor
  · rintro (_ | (_|_)) (_ | (_|_)) <;> simp [h5Role]
  · intro j
    have h : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide +kernel
    rcases h j with rfl | rfl | rfl
    · exact ⟨none, rfl⟩
    · exact ⟨some false, rfl⟩
    · exact ⟨some true, rfl⟩

/-- The reflected starters decompose exactly the represented cyclic distance classes,
for any number `r` of starters below `k` on `6*k` points. -/
theorem reflectedPackingGen (k r s : ℕ) (hk : r+1 ≤ k) (hs : s ≤ 1) :
    ∃ T : Blocks (ZMod (6*k)), IsTripleSystem T ∧ ∀ x y, x ≠ y →
      pairMultiplicity T x y = if ∃ p : Fin r × Fin 3,
        (reflectedDistance r s p : ZMod (6*k)) = y-x ∨
        (reflectedDistance r s p : ZMod (6*k)) = x-y then 1 else 0 := by
  classical
  letI : NeZero (6*k) := ⟨by omega⟩
  let a (i : Fin r) : ZMod (6*k) := (i.val+1 : ℕ)
  let b (i : Fin r) : ZMod (6*k) := (reflectedLower r s (i.val+1)+(i.val+1) : ℕ)
  let key (p : Fin r × Option Bool) : Fin r × Fin 3 := (p.1, h5Role p.2)
  have e (p : Fin r × Option Bool) :
      h5Diff a b p = (reflectedDistance r s (key p) : ZMod (6*k)) := by
    rcases p with ⟨i,(_ | (_|_))⟩ <;>
      simp [h5Diff, h5Ends, reflectedDistance, key, h5Role, a, b]
  have bounds (p : Fin r × Fin 3) :
      0 < reflectedDistance r s p ∧ reflectedDistance r s p < 3*k := by
    have hb := (reflectedDistance_range r s _).mp ⟨p,rfl⟩
    rcases hb with ⟨hp,hq⟩ | ⟨hp,hq,hr⟩ <;> constructor <;> omega
  have uniq : Function.Injective (h5Diff a b) := by
    intro p q he
    rw [e, e] at he
    have he' := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by have := (bounds (key p)).2; omega),
      ZMod.val_natCast_of_lt (by have := (bounds (key q)).2; omega)] at he'
    have hh := reflectedDistance_injective r s he'
    apply Prod.ext
    · change (key p).1 = (key q).1
      exact congrArg Prod.fst hh
    · exact h5Role_bijective.1 (congrArg Prod.snd hh)
  have noOpposite (p q : Fin r × Option Bool) : h5Diff a b p ≠ -h5Diff a b q := by
    intro he
    have hzero : (↑(reflectedDistance r s (key p) + reflectedDistance r s (key q)) : ZMod (6*k)) = 0 := by
      rw [Nat.cast_add, ← e, ← e, he, neg_add_cancel]
    have hh := congrArg ZMod.val hzero
    rw [ZMod.val_natCast_of_lt (by have := (bounds (key p)).2; have := (bounds (key q)).2; omega),
      ZMod.val_zero] at hh
    have := (bounds (key p)).1
    omega
  obtain ⟨T,hT,hcnt⟩ := h5Develops a b uniq noOpposite
  refine ⟨T,hT,fun x y hxy => ?_⟩
  rw [hcnt x y hxy]
  have he : (∃ p, h5Diff a b p = y-x ∨ h5Diff a b p = x-y) ↔
      (∃ p, (reflectedDistance r s p : ZMod (6*k)) = y-x ∨
        (reflectedDistance r s p : ZMod (6*k)) = x-y) := by
    constructor
    · rintro ⟨p,hp⟩
      exact ⟨key p, by simpa only [e] using hp⟩
    · rintro ⟨⟨i,j⟩,hp⟩
      obtain ⟨j',rfl⟩ := h5Role_bijective.2 j
      exact ⟨(i,j'), by simpa only [e, key] using hp⟩
  simp only [he]
private abbrev h5Parity {N : ℕ} (h : 2 ∣ N) : ZMod N →+* ZMod 2 := ZMod.castHom h _

private def h5Mate {N : ℕ} (h : 2 ∣ N) (e : ZMod N) (x : ZMod N) : ZMod N :=
  if h5Parity h x = 0 then x+e else x-e

private theorem h5ParityCases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide +kernel
  exact h x

private theorem h5Mate_involutive {N : ℕ} (h : 2 ∣ N) (e : ZMod N) (he : h5Parity h e = 1) :
    Function.Involutive (h5Mate h e) := by
  intro x
  rcases h5ParityCases (h5Parity h x) with hx | hx
  · simp [h5Mate, hx, he, -ZMod.castHom_apply]
  · have hp : h5Parity h (x-e) = 0 := by rw [map_sub, hx, he] <;> rfl
    simp [h5Mate, hx, hp, -ZMod.castHom_apply]

private theorem h5Mate_ne {N : ℕ} (h : 2 ∣ N) (e : ZMod N) (he : h5Parity h e = 1) (x : ZMod N) :
    h5Mate h e x ≠ x := by
  have hn : e ≠ 0 := by
    intro he0
    simpa [he0] using he
  unfold h5Mate
  split_ifs <;> simp [hn]

/-- Interpret a cyclic even distance and one odd orientation as a collection of prisms. -/
private theorem h5PrismFactors {N : ℕ} [NeZero N] (hN : 2 ∣ N) (d e : ZMod N)
    (hd : h5Parity hN d = 0) (he : h5Parity hN e = 1) (hnd : d+d ≠ 0) :
    ∃ f : Fin 3 → ZMod N → ZMod N, (∀ i, Function.Involutive (f i)) ∧
      (∀ i x, f i x ≠ x) ∧
      (∀ x y, (∃! i, f i x = y) ↔ y = x+d ∨ y = x-d ∨ y = h5Mate hN e x) ∧
      (∀ x i, f i x = x+d ∨ f i x = x-d ∨ f i x = h5Mate hN e x) := by
  classical
  let A := {x : ZMod N // h5Parity hN x = 0}
  let p : Equiv.Perm A :=
    { toFun := fun x => ⟨x.val+d, by simp [x.property, hd, -ZMod.castHom_apply]⟩
      invFun := fun x => ⟨x.val-d, by rw [map_sub, x.property, hd] <;> rfl⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun x => Subtype.ext (by simp) }
  let phi (x : A × Bool) := x.1.val + if x.2 then e else 0
  have phiP (x : A × Bool) : h5Parity hN (phi x) = if x.2 then 1 else 0 := by
    rcases x with ⟨x,_ | _⟩ <;> simp [phi, x.property, he, -ZMod.castHom_apply]
  let E : A × Bool ≃ ZMod N := Equiv.ofBijective phi ⟨by
    rintro ⟨x,b⟩ ⟨y,c⟩ h
    have hpar := congrArg (h5Parity hN) h
    rw [phiP, phiP] at hpar
    have hbc : b = c := by cases b <;> cases c <;> simp_all
    subst c
    have hf : x.val = y.val := add_right_cancel h
    cases Subtype.ext hf
    rfl, by
    intro x
    rcases h5ParityCases (h5Parity hN x) with hx | hx
    · exact ⟨(⟨x,hx⟩,false),by simp [phi]⟩
    · exact ⟨(⟨x-e,by rw [map_sub, hx, he] <;> rfl⟩,true),by simp [phi]⟩⟩
  have fwd (x : A × Bool) : E (p x.1,x.2) = E x+d := by
    change (x.1.val+d) + (if x.2 then e else 0) = (x.1.val + (if x.2 then e else 0))+d
    abel
  have bwd (x : A × Bool) : E (p.symm x.1,x.2) = E x-d := by
    change (x.1.val-d) + (if x.2 then e else 0) = (x.1.val + (if x.2 then e else 0))-d
    abel
  have flip (x : A × Bool) : E (x.1,!x.2) = h5Mate hN e (E x) := by
    rcases x with ⟨x,_|_⟩
    · change phi (x,true) = h5Mate hN e (phi (x,false))
      simp [h5Mate, phi, x.property, -ZMod.castHom_apply]
    · change phi (x,false) = h5Mate hN e (phi (x,true))
      simp [h5Mate, phi, x.property, he, -ZMod.castHom_apply]
  have h₂ (x : A) : p (p x) ≠ x := by
    intro heq
    have hh : x.val + d + d = x.val := congrArg Subtype.val heq
    exact hnd (add_left_cancel (show x.val+(d+d) = x.val+0 by simpa [add_assoc] using hh))
  obtain ⟨f, hf, hn, hc, hall⟩ := prism_factors p h₂
  refine ⟨fun i x => E (f i (E.symm x)), ?_, ?_, ?_, ?_⟩
  · intro i x
    simp only [Equiv.symm_apply_apply, hf i (E.symm x), Equiv.apply_symm_apply]
  · intro i x hh
    exact hn i (E.symm x) (E.injective (hh.trans (E.apply_symm_apply x).symm))
  · intro x y
    obtain ⟨u,rfl⟩ := E.surjective x
    obtain ⟨v,rfl⟩ := E.surjective y
    rw [← fwd, ← bwd, ← flip]
    simp only [Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
    exact hc u v
  · intro x i
    obtain ⟨u,rfl⟩ := E.surjective x
    rw [← fwd, ← bwd, ← flip]
    simpa only [Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq] using hall u i

section HoleFiveFactors

private def H5Factors (V : Type*) [DecidableEq V] (n : ℕ) (C : V → V → ℕ) : Prop :=
  ∃ f : Fin n → V → V, (∀ i, Function.Involutive (f i)) ∧
    (∀ i x, f i x ≠ x) ∧ ∀ x y, (∑ i, if f i x = y then 1 else 0) = C x y

private theorem h5FactorsAdd {V : Type*} [DecidableEq V] {a b : ℕ} {A B : V → V → ℕ}
    (hA : H5Factors V a A) (hB : H5Factors V b B) : H5Factors V (a+b) (fun x y => A x y+B x y) := by
  obtain ⟨f,hf,hn,hc⟩ := hA
  obtain ⟨g,hg,hm,hd⟩ := hB
  refine ⟨Fin.addCases f g, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (motive := fun i => Function.Involutive (Fin.addCases f g i)) ?_ ?_ i <;>
      intro j <;> simpa using (by first | exact hf j | exact hg j)
  · intro i
    refine Fin.addCases (motive := fun i => ∀ x : V, Fin.addCases f g i x ≠ x) ?_ ?_ i <;>
      intro j <;> simpa using (by first | exact hn j | exact hm j)
  · intro x y
    rw [Fin.sum_univ_add]
    simpa using congrArg₂ Nat.add (hc x y) (hd x y)

private theorem h5FactorsOne {V : Type*} [DecidableEq V] (f : V → V)
    (hf : Function.Involutive f) (hn : ∀ x, f x ≠ x) :
    H5Factors V 1 (fun x y => if f x = y then 1 else 0) := by
  exact ⟨fun _ => f, fun _ => hf, fun _ => hn, by simp⟩

variable {k : ℕ} [NeZero (6*k)]

private def h5Dist (x y : ZMod (6*k)) : ℕ := min (y-x).val (x-y).val

private theorem h5OppositeVal (z : ZMod (6*k)) (hz : z ≠ 0) : (-z).val = 6*k-z.val := by
  have hp : 0 < z.val := by
    by_contra! h
    exact hz (by simpa [Nat.eq_zero_of_le_zero h] using (ZMod.natCast_zmod_val z).symm)
  have hlt := ZMod.val_lt z
  have hc : ((6*k-z.val : ℕ) : ZMod (6*k)) = -z := by
    apply eq_neg_of_add_eq_zero_left
    calc
      ((6*k-z.val : ℕ) : ZMod (6*k)) + z = ((6*k-z.val : ℕ) : ZMod (6*k)) + (z.val : ZMod (6*k)) :=
        congrArg _ (ZMod.natCast_zmod_val z).symm
      _ = 0 := by rw [← Nat.cast_add, Nat.sub_add_cancel hlt.le, ZMod.natCast_self]
  rw [← hc, ZMod.val_natCast_of_lt (by omega)]

private theorem h5DistBounds (x y : ZMod (6*k)) (hxy : x ≠ y) :
    0 < h5Dist x y ∧ h5Dist x y ≤ 3*k := by
  have h := h5OppositeVal (y-x) (sub_ne_zero.mpr hxy.symm)
  rw [neg_sub] at h
  have hl := ZMod.val_lt (y-x)
  have hp : 0 < (y-x).val := by
    by_contra! h
    exact (sub_ne_zero.mpr hxy.symm) (by simpa [Nat.eq_zero_of_le_zero h] using (ZMod.natCast_zmod_val (y-x)).symm)
  unfold h5Dist
  omega

private theorem h5DistIff (x y : ZMod (6*k)) (d : ℕ) (hd : 0 < d) (hm : d ≤ 3*k) :
    h5Dist x y = d ↔ y = x+(d : ZMod (6*k)) ∨ y = x-(d : ZMod (6*k)) := by
  have hlt : d < 6*k := by omega
  have hk : 0 < 6*k := by omega
  have castVal (z : ZMod (6*k)) : z.val = d ↔ z = (d : ZMod (6*k)) := by
    constructor
    · intro h; rw [← ZMod.natCast_zmod_val z, h]
    · rintro rfl; exact ZMod.val_natCast_of_lt hlt
  have h₁ : (y-x).val = d ↔ y = x+(d : ZMod (6*k)) := by
    rw [castVal, sub_eq_iff_eq_add, add_comm]
  have h₂ : (x-y).val = d ↔ y = x-(d : ZMod (6*k)) := by
    rw [castVal, eq_sub_iff_add_eq, sub_eq_iff_eq_add, eq_comm, add_comm]
  rw [← h₁, ← h₂]
  by_cases h : y-x = 0
  · rw [sub_eq_zero.mp h, sub_self, ZMod.val_zero]
    simp [Nat.ne_of_lt hd, h5Dist]
  · have ho := h5OppositeVal _ h
    rw [neg_sub] at ho
    unfold h5Dist
    have hl := ZMod.val_lt (y-x)
    omega

private theorem h5NatParity (h : 2 ∣ 6*k) (d : ℕ) (i : ZMod 2) (hd : d % 2 = i.val) :
    h5Parity h (d : ZMod (6*k)) = i := by
  rw [map_natCast, ← ZMod.natCast_zmod_val i, ← hd]
  exact (ZMod.natCast_zmod_val (d : ZMod 2)).symm

private theorem h5ShortDoubleNe (d : ℕ) (hd : 0 < d) (hm : d < 3*k) :
    (d : ZMod (6*k))+(d : ZMod (6*k)) ≠ 0 := by
  rw [← Nat.cast_add]
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
  omega

private theorem h5AntipodeDouble : ((3*k : ℕ) : ZMod (6*k)) + ((3*k : ℕ) : ZMod (6*k)) = 0 := by
  rw [← Nat.cast_add, show 3*k+3*k = 6*k by omega, ZMod.natCast_self]

private theorem h5AntipodeNeg : -((3*k : ℕ) : ZMod (6*k)) = ((3*k : ℕ) : ZMod (6*k)) :=
  (eq_neg_of_add_eq_zero_left h5AntipodeDouble).symm

private theorem h5MateOrient (h : 2 ∣ 6*k) (e : ZMod (6*k)) (x y : ZMod (6*k)) :
    (h5Mate h e x = y ∨ h5Mate h (-e) x = y) ↔ y = x+e ∨ y = x-e := by
  by_cases hx : h5Parity h x = 0 <;>
    simp only [h5Mate, hx, ite_true, ite_false, sub_eq_add_neg, neg_neg, eq_comm] <;> tauto

private theorem h5MateDisjoint (h : 2 ∣ 6*k) (e : ZMod (6*k)) (he : e+e ≠ 0) (x y : ZMod (6*k)) :
    ¬ (h5Mate h e x = y ∧ h5Mate h (-e) x = y) := by
  rintro ⟨h₁,h₂⟩
  have heq := h₁.trans h₂.symm
  apply he
  by_cases hx : h5Parity h x = 0 <;>
    simp only [h5Mate, hx, ite_true, ite_false, sub_eq_add_neg, neg_neg, add_left_cancel_iff] at heq
  · exact eq_neg_iff_add_eq_zero.mp heq
  · exact eq_neg_iff_add_eq_zero.mp heq.symm

private theorem h5MateSum (h : 2 ∣ 6*k) (e : ℕ) (he : 0 < e) (hm : e < 3*k)
    (x y : ZMod (6*k)) :
    (if h5Mate h (e : ZMod (6*k)) x = y then 1 else 0) +
    (if h5Mate h (-(e : ZMod (6*k))) x = y then 1 else 0) =
    if h5Dist x y = e then 1 else 0 := by
  simp only [h5DistIff _ _ _ he hm.le, ← h5MateOrient h]
  have hn := h5MateDisjoint h _ (h5ShortDoubleNe e he hm) x y
  split_ifs <;> tauto

private theorem h5AntipodeMate (h : 2 ∣ 6*k) (hk : 0 < k) (x y : ZMod (6*k)) :
    h5Mate h ((3*k : ℕ) : ZMod (6*k)) x = y ↔ h5Dist x y = 3*k := by
  rw [h5DistIff _ _ _ (by omega) le_rfl, ← h5MateOrient h, h5AntipodeNeg, or_self]

private theorem h5OddFactors (h : 2 ∣ 6*k) (e : ℕ) (he : 0 < e) (hm : e < 3*k) (ho : e%2 = 1) :
    H5Factors (ZMod (6*k)) 2 (fun x y => if h5Dist x y = e then 1 else 0) := by
  have hp := h5NatParity h e 1 (by change e % 2 = 1; exact ho)
  have hn : h5Parity h (-(e : ZMod (6*k))) = 1 := by rw [map_neg, hp]; decide
  have H := h5FactorsAdd
    (h5FactorsOne _ (h5Mate_involutive h _ hp) (h5Mate_ne h _ hp))
    (h5FactorsOne _ (h5Mate_involutive h _ hn) (h5Mate_ne h _ hn))
  simpa only [h5MateSum h e he hm] using H

private theorem h5AntipodeFactors (hk : 0 < k) :
    H5Factors (ZMod (6*k)) 1 (fun x y => if h5Dist x y = 3*k then 1 else 0) := by
  let e : ZMod (6*k) := (3*k : ℕ)
  have hn : e ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    dsimp [e] at hv
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  have hf : Function.Involutive (fun x : ZMod (6*k) => x+e) := by
    intro x; change x+e+e = x; rw [add_assoc, h5AntipodeDouble, add_zero]
  have H := h5FactorsOne _ hf (fun x h => hn (add_left_cancel (show x+e = x+0 by simpa using h)))
  have hh (x y : ZMod (6*k)) : x+e = y ↔ h5Dist x y = 3*k := by
    rw [h5DistIff _ _ _ (by omega) le_rfl, sub_eq_add_neg, h5AntipodeNeg, or_self, eq_comm]
  simpa only [hh] using H

private theorem h5PrismCount (h : 2 ∣ 6*k) (d e : ℕ) (hd : 0 < d) (hm : d < 3*k)
    (hd₂ : d%2 = 0) (he₂ : e%2 = 1) :
    H5Factors (ZMod (6*k)) 3 (fun x y => if h5Dist x y = d ∨
      h5Mate h (e : ZMod (6*k)) x = y then 1 else 0) := by
  classical
  obtain ⟨f,hf,hn,hc,ha⟩ := h5PrismFactors h _ _
    (h5NatParity h d 0 (by simpa using hd₂))
    (h5NatParity h e 1 (by change e % 2 = 1; exact he₂)) (h5ShortDoubleNe d hd hm)
  refine ⟨f,hf,hn,fun x y => ?_⟩
  have H (x y : ZMod (6*k)) : (h5Dist x y = d ∨ h5Mate h (e : ZMod (6*k)) x = y) ↔
      ∃! i, f i x = y := by
    rw [hc, h5DistIff _ _ _ hd hm.le]
    aesop
  have hs : (∑ i, if f i x = y then 1 else 0) = (Finset.univ.filter (fun i => f i x = y)).card := by
    simp [Finset.sum_ite]
  dsimp only
  rw [hs]
  split_ifs with hh
  · rw [Finset.card_eq_one_iff_existsUnique]
    simpa using (H x y).1 hh
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hy := (Finset.mem_filter.mp hi).2
    exact hh ((H x y).2 ((hc x y).2 (by simpa only [hy] using (ha x i))))

private theorem h5PairedShort (h : 2 ∣ 6*k) (d e : ℕ) (hd : 0 < d) (hm : d < 3*k)
    (he : 0 < e) (hem : e < 3*k) (hd₂ : d%2 = 0) (he₂ : e%2 = 1) :
    H5Factors (ZMod (6*k)) 4 (fun x y => (if h5Dist x y = d then 1 else 0) +
      (if h5Dist x y = e then 1 else 0)) := by
  have hp := h5NatParity h e 1 (by change e % 2 = 1; exact he₂)
  have hn : h5Parity h (-(e : ZMod (6*k))) = 1 := by rw [map_neg, hp]; decide
  have H := h5FactorsAdd (h5PrismCount h d e hd hm hd₂ he₂)
    (h5FactorsOne _ (h5Mate_involutive h _ hn) (h5Mate_ne h _ hn))
  have hh (x y : ZMod (6*k)) : ¬ (h5Dist x y = d ∧ h5Mate h (e : ZMod (6*k)) x = y) := by
    rintro ⟨ha,hb⟩
    have hc : h5Dist x y = e := (h5DistIff _ _ _ he hem.le).2 ((h5MateOrient h _ _ _).1 (Or.inl hb))
    omega
  have heq (x y : ZMod (6*k)) :
      (if h5Dist x y = d ∨ h5Mate h (e : ZMod (6*k)) x = y then 1 else 0) =
      (if h5Dist x y = d then 1 else 0) + (if h5Mate h (e : ZMod (6*k)) x = y then 1 else 0) := by
    have := hh x y
    split_ifs <;> first | rfl | tauto
  simpa only [heq, Nat.add_assoc, h5MateSum h e he hem] using H

private theorem h5PairedAntipode (h : 2 ∣ 6*k) (d : ℕ) (hd : 0 < d) (hm : d < 3*k)
    (hd₂ : d%2 = 0) (he₂ : (3*k)%2 = 1) :
    H5Factors (ZMod (6*k)) 3 (fun x y => (if h5Dist x y = d then 1 else 0) +
      (if h5Dist x y = 3*k then 1 else 0)) := by
  have hh (x y : ZMod (6*k)) :
      (if h5Dist x y = d ∨ h5Dist x y = 3*k then 1 else 0) =
      (if h5Dist x y = d then 1 else 0) + (if h5Dist x y = 3*k then 1 else 0) := by
    split_ifs <;> omega
  simpa only [h5AntipodeMate h (by omega), hh] using h5PrismCount h d (3*k) hd hm hd₂ he₂

private theorem h5Adjacent (h : 2 ∣ 6*k) (d : ℕ) (hd : 0 < d) (hm : d+1 < 3*k) :
    H5Factors (ZMod (6*k)) 4 (fun x y => (if h5Dist x y = d then 1 else 0) +
      (if h5Dist x y = d+1 then 1 else 0)) := by
  by_cases hp : d%2 = 0
  · exact h5PairedShort h d (d+1) hd (by omega) (by omega) hm hp (by omega)
  · simpa only [Nat.add_comm] using
      h5PairedShort h (d+1) d (by omega) hm hd (by omega) (by omega) (by omega)


private theorem h5FactorsZero {V : Type*} [DecidableEq V] : H5Factors V 0 (fun _ _ => 0) :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun _ _ => by simp⟩

private theorem h5FactorsCast {V : Type*} [DecidableEq V] {n m : ℕ} {C D : V → V → ℕ}
    (H : H5Factors V n C) (hnm : n = m) (hCD : ∀ x y, C x y = D x y) : H5Factors V m D := by
  subst hnm
  obtain ⟨f,hf,hn,hc⟩ := H
  exact ⟨f,hf,hn,fun x y => (hc x y).trans (hCD x y)⟩

/-- Consecutive distances `A, …, A+n-1` (all short) split into `2*n` one-factors when
`A` is odd or `n` is even. -/
private theorem h5Interval (h : 2 ∣ 6*k) (n : ℕ) : ∀ A, 0 < A → A + n ≤ 3*k →
    (A % 2 = 1 ∨ n % 2 = 0) →
    H5Factors (ZMod (6*k)) (2*n)
      (fun x y => if A ≤ h5Dist x y ∧ h5Dist x y < A + n then 1 else 0) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hA hn hc
  rcases n with _ | _ | n
  · exact h5FactorsCast h5FactorsZero rfl (fun x y => by (try dsimp only); split_ifs <;> omega)
  · exact h5FactorsCast (h5OddFactors h A hA (by omega) (by omega)) rfl
      (fun x y => by (try dsimp only); split_ifs <;> omega)
  · exact h5FactorsCast (h5FactorsAdd (h5Adjacent h A hA (by omega))
      (ih n (by omega) (A+2) (by omega) (by omega) (by omega))) (by omega)
      (fun x y => by (try dsimp only); split_ifs <;> omega)

/-- The starter shift: one exactly when `r ≡ 2 (mod 4)`. -/
def h5Shift (r : ℕ) : ℕ := if r % 4 = 2 then 1 else 0

set_option maxHeartbeats 2000000 in
/-- Factor the complement of the reflected starter distances into `6*(k-r)-1` one-factors. -/
private theorem h5Complement (r : ℕ) (hrk : r+1 ≤ k) :
    ∃ f : Fin (6*(k-r)-1) → ZMod (6*k) → ZMod (6*k), (∀ i, Function.Involutive (f i)) ∧
      (∀ i x, f i x ≠ x) ∧ ∀ x y, x ≠ y →
        (∑ i, if f i x = y then 1 else 0) =
          if ∃ p, reflectedDistance r (h5Shift r) p = h5Dist x y then 0 else 1 := by
  classical
  have h : 2 ∣ 6*k := ⟨3*k, by omega⟩
  have hsv : h5Shift r = if r % 4 = 2 then 1 else 0 := rfl
  generalize h5Shift r = s at hsv ⊢
  have hsmax : s ≤ 1 := by rw [hsv]; split <;> omega
  obtain ⟨mid, hmid⟩ : ∃ m, m = r+1+s+2*((r+1)/2)+r/2 := ⟨_, rfl⟩
  have residual (d : ℕ) (hd : 0 < d) (hm : d ≤ 3*k) :
      (¬ ∃ p, reflectedDistance r s p = d) ↔ (d = mid ∨ (s = 1 ∧ d = r+1) ∨ 3*r+2+s ≤ d) := by
    rw [reflectedDistance_range]
    constructor
    · intro hh
      have h1 : ¬ (0 < d ∧ d ≤ r) := fun h' => hh (Or.inl h')
      have h2 : ¬ (r+1+s ≤ d ∧ d ≤ 3*r+1+s ∧ d ≠ r+1+s+2*((r+1)/2)+r/2) :=
        fun h' => hh (Or.inr h')
      omega
    · intro hh h'
      rcases h' with h' | h' <;> omega
  have finish {n : ℕ} {C : ZMod (6*k) → ZMod (6*k) → ℕ} (H : H5Factors (ZMod (6*k)) n C)
      (hn : n = 6*(k-r)-1)
      (HC : ∀ x y, x ≠ y → 0 < h5Dist x y → h5Dist x y ≤ 3*k → C x y =
        if h5Dist x y = mid ∨ (s = 1 ∧ h5Dist x y = r+1) ∨ 3*r+2+s ≤ h5Dist x y then 1 else 0) :
      ∃ f : Fin (6*(k-r)-1) → ZMod (6*k) → ZMod (6*k), (∀ i, Function.Involutive (f i)) ∧
        (∀ i x, f i x ≠ x) ∧ ∀ x y, x ≠ y →
          (∑ i, if f i x = y then 1 else 0) =
            if ∃ p, reflectedDistance r s p = h5Dist x y then 0 else 1 := by
    subst hn
    obtain ⟨f,hf,hn,hc⟩ := H
    refine ⟨f,hf,hn,fun x y hxy => ?_⟩
    obtain ⟨hd,hm⟩ := h5DistBounds x y hxy
    have hr := residual _ hd hm
    rw [hc, HC x y hxy hd hm]
    by_cases H : ∃ p, reflectedDistance r s p = h5Dist x y
    · rw [if_pos H, if_neg (fun hP => hr.mpr hP H)]
    · rw [if_neg H, if_pos (hr.mp H)]
  have hr4 : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  rcases hr4 with hr4 | hr4 | hr4 | hr4
  · have hs0 : s = 0 := by rw [hsv, if_neg (by omega)]
    by_cases hk : k % 2 = 0
    · -- mid odd, the interval from 3r+2 has even length, the antipode alone.
      apply finish (h5FactorsAdd (h5OddFactors h mid (by omega) (by omega) (by omega))
        (h5FactorsAdd (h5Interval h (3*k-(3*r+2)) (3*r+2) (by omega) (by omega) (by omega))
          (h5AntipodeFactors (by omega)))) (by omega)
      intro x y hxy hd hm
      try dsimp only
      split_ifs <;> omega
    · -- mid odd, the interval stops at 3k-2, and 3k-1 (even) joins the antipode.
      apply finish (h5FactorsAdd (h5OddFactors h mid (by omega) (by omega) (by omega))
        (h5FactorsAdd (h5Interval h (3*k-1-(3*r+2)) (3*r+2) (by omega) (by omega) (by omega))
          (h5PairedAntipode h (3*k-1) (by omega) (by omega) (by omega) (by omega)))) (by omega)
      intro x y hxy hd hm
      try dsimp only
      split_ifs <;> omega
  · have hs0 : s = 0 := by rw [hsv, if_neg (by omega)]
    by_cases hk : k % 2 = 1
    · -- mid even joins the antipode; the interval starts odd.
      apply finish (h5FactorsAdd (h5PairedAntipode h mid (by omega) (by omega) (by omega) (by omega))
        (h5Interval h (3*k-(3*r+2)) (3*r+2) (by omega) (by omega) (by omega))) (by omega)
      intro x y hxy hd hm
      try dsimp only
      split_ifs <;> omega
    · -- mid even joins 3r+2 (odd); the rest of the interval has even length.
      apply finish (h5FactorsAdd (h5PairedShort h mid (3*r+2) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega))
        (h5FactorsAdd (h5Interval h (3*k-(3*r+3)) (3*r+3) (by omega) (by omega) (by omega))
          (h5AntipodeFactors (by omega)))) (by omega)
      intro x y hxy hd hm
      try dsimp only
      split_ifs <;> omega
  · -- shift one: mid and r+1 are odd, the interval starts odd.
    have hs1 : s = 1 := by rw [hsv, if_pos hr4]
    apply finish (h5FactorsAdd (h5OddFactors h mid (by omega) (by omega) (by omega))
      (h5FactorsAdd (h5OddFactors h (r+1) (by omega) (by omega) (by omega))
        (h5FactorsAdd (h5Interval h (3*k-(3*r+3)) (3*r+3) (by omega) (by omega) (by omega))
          (h5AntipodeFactors (by omega))))) (by omega)
    intro x y hxy hd hm
    try dsimp only
    split_ifs <;> omega
  · have hs0 : s = 0 := by rw [hsv, if_neg (by omega)]
    -- mid odd, the interval starts odd.
    apply finish (h5FactorsAdd (h5OddFactors h mid (by omega) (by omega) (by omega))
      (h5FactorsAdd (h5Interval h (3*k-(3*r+2)) (3*r+2) (by omega) (by omega) (by omega))
        (h5AntipodeFactors (by omega)))) (by omega)
    intro x y hxy hd hm
    try dsimp only
    split_ifs <;> omega

/-- The one-hole design with hole `6*(k-r)-1` on `6*k` outside points. -/
theorem holeFive_cyclic (k r : ℕ) (hrk : r+1 ≤ k) :
    ∃ G : Blocks (Fin (6*k) ⊕ Fin (6*(k-r)-1)),
      IsSingletonHoleGDD (t := 6*k) (w := 6*(k-r)-1) G := by
  classical
  letI : NeZero (6*k) := ⟨by omega⟩
  let s := h5Shift r
  have hs : s ≤ 1 := by unfold s h5Shift; split <;> omega
  obtain ⟨T,hT,hcount⟩ := reflectedPackingGen k r s hrk hs
  obtain ⟨f,hf,hn,hcomp⟩ := h5Complement r hrk
  let E : Fin (6*k) ≃ ZMod (6*k) := (ZMod.finEquiv _).toEquiv
  apply holeOfMatchings (T.map (Finset.map E.symm.toEmbedding)) ((isTripleSystem_map _ _).2 hT)
    (fun i x => E.symm (f i (E x)))
  · intro i x
    simp only [Equiv.apply_symm_apply, hf i (E x), Equiv.symm_apply_apply]
  · intro i x he
    exact hn i (E x) (E.symm_apply_eq.mp he)
  · intro x y hxy
    have hne := fun he => hxy (E.injective he)
    rw [h5Relabel, Equiv.symm_symm, hcount _ _ hne]
    simp only [Equiv.symm_apply_eq, hcomp _ _ hne]
    have H : (∃ p, (reflectedDistance r s p : ZMod (6*k)) = E y-E x ∨
        (reflectedDistance r s p : ZMod (6*k)) = E x-E y) ↔
        ∃ p, reflectedDistance r s p = h5Dist (E x) (E y) := by
      apply exists_congr
      intro p
      let d := reflectedDistance r s p
      have hb : 0 < d ∧ d ≤ 3*k := by
        have hr := (reflectedDistance_range r s d).mp ⟨p,rfl⟩
        omega
      change ((d : ZMod (6*k)) = E y-E x ∨ (d : ZMod (6*k)) = E x-E y) ↔ _
      rw [eq_comm (a := d), h5DistIff _ _ _ hb.1 hb.2]
      constructor
      · rintro (h | h)
        · left; rw [h]; abel
        · right; rw [h]; abel
      · rintro (h | h)
        · left; rw [h]; abel
        · right; rw [h]; abel
    by_cases h : ∃ p, reflectedDistance r s p = h5Dist (E x) (E y)
    · rw [if_pos (H.mpr h), if_pos h]
    · rw [if_neg (h ∘ H.mp), if_neg h]

end HoleFiveFactors

/-- A one-hole 3-GDD of type `1^t w^1` at index one for `w ≡ 5 (mod 6)`, `t ≡ 0 (mod 6)`,
`w + 1 ≤ t`. -/
theorem holeFive_exists {t w : ℕ} (hw : w % 6 = 5) (ht : t % 6 = 0) (hsize : w + 1 ≤ t) :
    ∃ B, IsSingletonHoleGDD (t := t) (w := w) B := by
  obtain ⟨k, rfl⟩ : ∃ k, t = 6*k := ⟨t/6, by omega⟩
  obtain ⟨r, hrk, rfl⟩ : ∃ r, r + 1 ≤ k ∧ w = 6*(k-r)-1 :=
    ⟨(6*k-1-w)/6, by omega, by omega⟩
  exact holeFive_cyclic k r hrk

/-- For odd hole order, use `singletonHoleGDD_exists` in residues one and three, and the cyclic
hole construction in residue five. -/
theorem singletonHoleGDD_exists_odd {t w : ℕ}
    (h : ((w % 6 = 1 ∨ w % 6 = 3) ∧ ((t + w) % 6 = 1 ∨ (t + w) % 6 = 3)) ∨
      (w % 6 = 5 ∧ t % 6 = 0))
    (hsize : w + 1 ≤ t) : ∃ B, IsSingletonHoleGDD (t := t) (w := w) B := by
  rcases h with ⟨hw, hv⟩ | ⟨hw, ht⟩
  · exact singletonHoleGDD_exists hw hv hsize
  · exact holeFive_exists hw ht hsize

/-- With the hole design supplied: keep the local fill inside the hole and add `k` copies
of the outside design. -/
theorem oneHoleTransfer_of_hole {n n₀ t s k : ℕ} {quota : Fin s → Fin s → ℕ}
    {A : Blocks (Fin n₀ ⊕ Fin s)} (hA : IsLocalFill k quota A) (hn : t + n₀ = n)
    (hD : ∃ D, IsSingletonHoleGDD (t := t) (w := n₀+s) D) :
    ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill k quota B := by
  obtain ⟨D, hD⟩ := hD
  let e : (Fin t ⊕ (Fin n₀ ⊕ Fin s)) ≃ Fin n ⊕ Fin s :=
    (Equiv.sumAssoc (Fin t) (Fin n₀) (Fin s)).symm.trans
      (Equiv.sumCongr (finSumFinEquiv.trans (finCongr hn)) (Equiv.refl _))
  let f : (Fin t ⊕ Fin (n₀+s)) ≃ Fin t ⊕ (Fin n₀ ⊕ Fin s) :=
    Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm
  let A' : Blocks (Fin t ⊕ (Fin n₀ ⊕ Fin s)) := A.map (Finset.map Function.Embedding.inr)
  let D' := D.map (Finset.map f.toEmbedding)
  have hzero (a : Fin t) (y : Fin t ⊕ (Fin n₀ ⊕ Fin s)) :
      pairMultiplicity A' (.inl a) y = 0 :=
    pairMultiplicity_map_of_not_mem_range _ _ (by rintro ⟨z, hz⟩; cases hz) _
  have hd (x y : Fin t ⊕ (Fin n₀ ⊕ Fin s)) (hxy : x ≠ y) :
      pairMultiplicity D' x y = match x, y with
        | .inr _, .inr _ => 0
        | _, _ => 1 := by
    have hp := pairMultiplicity_map f.toEmbedding D (f.symm x) (f.symm y)
    simp only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] at hp
    dsimp only [D']
    rw [hp, hD.2 _ _ (fun h => hxy (f.symm.injective h))]
    cases x <;> cases y <;> rfl
  refine ⟨(A' + k • D').map (Finset.map e.toEmbedding), ?_, ?_⟩
  · exact (isTripleSystem_map _ _).2 (((isTripleSystem_map _ _).2 hA.1).add
      (((isTripleSystem_map _ _).2 hD.1).nsmul k))
  · intro x y hxy
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    have hne : x ≠ y := fun h => hxy (congrArg e h)
    rw [show e x = e.toEmbedding x from rfl, show e y = e.toEmbedding y from rfl,
      pairMultiplicity_map, pairMultiplicity_add, pairMultiplicity_nsmul, hd _ _ hne]
    cases x with
    | inl a => cases y <;> simp only [hzero, mul_one, zero_add] <;> rfl
    | inr a =>
      cases y with
      | inl b =>
        rw [pairMultiplicity_comm A', hzero, mul_one, zero_add]
        cases a <;> rfl
      | inr b =>
        change pairMultiplicity A' (Function.Embedding.inr a) (Function.Embedding.inr b) +
          k * 0 = _
        dsimp only [A']
        rw [pairMultiplicity_map, hA.2 _ _ (fun h => hne (congrArg Sum.inr h)),
          mul_zero, add_zero]
        cases a <;> cases b <;> rfl

/-- Hole transfer for a hole of order 5 mod 6: the outside order must be 0 mod 6. -/
theorem oneHoleTransferFive {n n₀ t s k : ℕ} {quota : Fin s → Fin s → ℕ}
    {A : Blocks (Fin n₀ ⊕ Fin s)} (hA : IsLocalFill k quota A) (hn : t + n₀ = n)
    (hw : (n₀+s) % 6 = 5) (ht : t % 6 = 0) (hsize : n₀+s+1 ≤ t) :
    ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill k quota B :=
  oneHoleTransfer_of_hole hA hn (holeFive_exists hw ht hsize)

/-- Hole transfer for every odd hole order (admissible holes and holes of order 5 mod 6). -/
theorem oneHoleTransfer_odd {n n₀ t s k : ℕ} {quota : Fin s → Fin s → ℕ}
    {A : Blocks (Fin n₀ ⊕ Fin s)} (hA : IsLocalFill k quota A) (hn : t + n₀ = n)
    (h : (((n₀+s) % 6 = 1 ∨ (n₀+s) % 6 = 3) ∧
        ((t+(n₀+s)) % 6 = 1 ∨ (t+(n₀+s)) % 6 = 3)) ∨ ((n₀+s) % 6 = 5 ∧ t % 6 = 0))
    (hsize : n₀+s+1 ≤ t) :
    ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill k quota B :=
  oneHoleTransfer_of_hole hA hn (singletonHoleGDD_exists_odd h hsize)

#print axioms holeOfMatchings
#print axioms reflectedPackingGen
#print axioms holeFive_cyclic
#print axioms holeFive_exists
#print axioms singletonHoleGDD_exists_odd
#print axioms oneHoleTransfer_of_hole
#print axioms oneHoleTransferFive
#print axioms oneHoleTransfer_odd

end SarvateZhang
