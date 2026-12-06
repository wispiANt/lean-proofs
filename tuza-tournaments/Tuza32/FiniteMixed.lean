module

public import Tuza32.FiniteOddScore

@[expose] public section

open Finset

namespace Tuza32.Finite

variable {n : ℕ}

/-- The extra code `none` denotes the anchor with one vertex on each side. -/
def mixedCode (lab : Fin n → Fin 3) (B : Finset (Fin n)) : Option (Fin 6) :=
  if (B.filter fun v => lab v = 0).card = 1 ∧ (B.filter fun v => lab v = 1).card = 1 then none
  else some (blockCode lab B)

def mixedProfile : Option (Fin 6) → Fin 3 → ℕ
  | none => fun _ => 1
  | some j => profOf j

def mixedOK (lab : Fin n → Fin 3) (bs : List (Finset (Fin n))) : Bool :=
  bs.all fun B => decide (∀ c : Fin 3, (B.filter fun v => lab v = c).card = mixedProfile (mixedCode lab B) c)

abbrev mixedWeight (lab : Fin n → Fin 3) :=
  @weightBy n (Option (Fin 6)) instBEqOfDecidableEq (mixedCode lab)

open scoped Classical
noncomputable section
variable {adj : Fin n → Fin n → Prop}

private def crossSets (adj : Fin n → Fin n → Prop) (x : Fin n) : Finset (Finset (Fin n)) :=
  univ.filter fun S => ∀ j : Fin 3, (S.filter fun v => colA adj x v = j).card = 1

private lemma cross_card (hT : IsTournament adj) {x : Fin n} {a : ℕ} (hx : outdeg adj x = a) :
    (crossSets adj x).card = a * (n - 1 - a) := by
  let O := (univ : Finset (Fin n)).filter fun v => colA adj x v = 1
  let I := (univ : Finset (Fin n)).filter fun v => colA adj x v = 2
  let f (p : Fin n × Fin n) : Finset (Fin n) := {x, p.1, p.2}
  have hx0 : colA adj x x = 0 := colA_eq_zero.2 rfl
  have hp (p : Fin n × Fin n) (hp : p ∈ O ×ˢ I) :
      (∀ j, ((f p).filter fun v => colA adj x v = j).card = 1) ∧
      ((f p).filter fun v => colA adj x v = 1) = {p.1} ∧
      ((f p).filter fun v => colA adj x v = 2) = {p.2} := by
    obtain ⟨ho, hi⟩ := mem_product.1 hp
    have h1 := (mem_filter.1 (show p.1 ∈ O from ho)).2
    have h2 := (mem_filter.1 (show p.2 ∈ I from hi)).2
    have e (j) : (f p).filter (fun v => colA adj x v = j) =
        (![({x} : Finset (Fin n)), {p.1}, {p.2}] : Fin 3 → Finset (Fin n)) j := by
      fin_cases j <;> simp [f, filter_insert, filter_singleton, hx0, h1, h2]
    exact ⟨fun j => by rw [e]; fin_cases j <;> simp, e 1, e 2⟩
  have e : (O ×ˢ I).image f = crossSets adj x := by
    ext S
    constructor
    · intro h
      obtain ⟨p, hP, rfl⟩ := mem_image.1 h
      exact mem_filter.2 ⟨mem_univ _, (hp p hP).1⟩
    · intro h
      have hs := (mem_filter.1 h).2
      obtain ⟨u, hu⟩ := card_eq_one.1 (hs 1)
      obtain ⟨v, hv⟩ := card_eq_one.1 (hs 2)
      have hu' : u ∈ S.filter (fun w => colA adj x w = 1) := by rw [hu]; simp
      have hv' : v ∈ S.filter (fun w => colA adj x w = 2) := by rw [hv]; simp
      obtain ⟨w, hw⟩ := card_eq_one.1 (hs 0)
      have hw' : w ∈ S.filter (fun v => colA adj x v = 0) := by rw [hw]; simp
      have hwx := colA_eq_zero.1 (mem_filter.1 hw').2
      subst w
      refine mem_image.2 ⟨(u,v), mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu').2⟩,
        mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv').2⟩⟩, ?_⟩
      ext y
      simp only [f, mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact (mem_filter.1 hw').1
        · exact (mem_filter.1 hu').1
        · exact (mem_filter.1 hv').1
      · intro hy
        rcases fin3_cases (colA adj x y) with h | h | h
        · exact Or.inl (colA_eq_zero.1 h)
        · have h' : y ∈ S.filter (fun v => colA adj x v = 1) := mem_filter.2 ⟨hy, h⟩
          rw [hu, mem_singleton] at h'
          exact Or.inr (Or.inl h')
        · have h' : y ∈ S.filter (fun v => colA adj x v = 2) := mem_filter.2 ⟨hy, h⟩
          rw [hv, mem_singleton] at h'
          exact Or.inr (Or.inr h')
  rw [← e, card_image_of_injOn, card_product]
  · have ho : O.card = a := by simpa [O, hx] using colA_card hT x 1
    have hi : I.card = n - 1 - a := by simpa [I, hx] using colA_card hT x 2
    rw [ho, hi]
  · intro p hp' p' hp'' hh
    obtain ⟨_, h1, h2⟩ := hp p hp'
    obtain ⟨_, h1', h2'⟩ := hp p' hp''
    rw [hh, h1'] at h1
    rw [hh, h2'] at h2
    exact Prod.ext (by simpa using h1.symm) (by simpa using h2.symm)

private lemma cyc_subset_cross (hT : IsTournament adj) (x : Fin n) : cycAt adj x ⊆ crossSets adj x := by
  intro S hS
  obtain ⟨hC, hx⟩ := mem_filter.1 hS
  obtain ⟨h3, hn⟩ := mem_filter.1 hC
  have hz : (S.filter fun v => colA adj x v = 0) = {x} := by
    ext v
    by_cases e : v = x <;> simp [colA_eq_zero, e, hx]
  have hs := sum_profile (colA adj x) S
  rw [(mem_powersetCard.1 h3).2, hz, card_singleton] at hs
  have h0 : (S.filter fun v => colA adj x v = 0).card = 1 := by rw [hz, card_singleton]
  have htwo (s t : Fin 3) (hs' : s = 1 ∨ s = 2) (ht0 : t ≠ 0) (hts : t ≠ s)
      (hc : (S.filter fun v => colA adj x v = s).card = 2)
      (ht : (S.filter fun v => colA adj x v = t).card = 0) : False := by
    apply hn (anch_trans hT s hs' h0 hc ?_)
    intro v hv
    by_contra! h
    have e : colA adj x v = t := by
      rcases fin3_cases (colA adj x v) with hvcol | hvcol | hvcol
      · exact (h.1 hvcol).elim
      · rcases hs' with rfl | rfl
        · exact (h.2 hvcol).elim
        · rcases fin3_cases t with ht' | ht' | ht'
          · exact (ht0 ht').elim
          · exact hvcol.trans ht'.symm
          · exact (hts ht').elim
      · rcases hs' with rfl | rfl
        · rcases fin3_cases t with ht' | ht' | ht'
          · exact (ht0 ht').elim
          · exact (hts ht').elim
          · exact hvcol.trans ht'.symm
        · exact (h.2 hvcol).elim
    have hl : v ∈ S.filter (fun w => colA adj x w = t) := mem_filter.2 ⟨hv, e⟩
    rw [card_eq_zero.1 ht] at hl
    simp at hl
  have h1 : (S.filter fun v => colA adj x v = 1).card = 1 := by
    rcases (show (S.filter fun v => colA adj x v = 1).card = 0 ∨
        (S.filter fun v => colA adj x v = 1).card = 1 ∨
        (S.filter fun v => colA adj x v = 1).card = 2 by omega) with h | h | h
    · exact (htwo 2 1 (Or.inr rfl) (by decide) (by decide) (by omega) h).elim
    · exact h
    · exact (htwo 1 2 (Or.inl rfl) (by decide) (by decide) h (by omega)).elim
  have h2 : (S.filter fun v => colA adj x v = 2).card = 1 := by omega
  exact mem_filter.2 ⟨mem_univ _, fun j => by fin_cases j <;> assumption⟩

lemma cycAt_le_cross (hT : IsTournament adj) {x : Fin n} {a : ℕ} (hx : outdeg adj x = a) :
    (cycAt adj x).card ≤ a * (n - 1 - a) :=
  (card_le_card (cyc_subset_cross hT x)).trans_eq (cross_card hT hx)

private lemma mixed_frac (hT : IsTournament adj) {x : Fin n} {a : ℕ} (hx : outdeg adj x = a)
    (σ : Equiv.Perm (Fin n)) (hσ : Resp (colA adj x) (labA n a) σ) (B : Finset (Fin n))
    (hp : ∀ j : Fin 3, (B.filter fun v => labA n a v = j).card = 1) :
    typeFrac adj (colA adj x) (labA n a) B =
      1 - ((cycAt adj x).card : ℚ) / ((a * (n - 1 - a) : ℕ) : ℚ) := by
  have e : typeSets (colA adj x) (labA n a) B = crossSets adj x := by
    ext S
    simp [typeSets, crossSets, SameProfile, hp]
  have e₂ : (crossSets adj x).filter (fun S => S ∉ transSets adj) = cycAt adj x := by
    ext S
    constructor
    · intro h
      obtain ⟨hS, hn⟩ := mem_filter.1 h
      have hp' := (mem_filter.1 hS).2
      have h3 : S.card = 3 := by rw [sum_profile (colA adj x) S, hp', hp', hp']
      have hx' : x ∈ S := by
        obtain ⟨y, hy⟩ := card_pos.1 (show 0 < (S.filter fun v => colA adj x v = 0).card by rw [hp']; decide)
        obtain ⟨hy, h⟩ := mem_filter.1 hy
        rwa [colA_eq_zero.1 h] at hy
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, h3⟩, hn⟩, hx'⟩
    · intro h
      exact mem_filter.2 ⟨cyc_subset_cross hT x h, (mem_filter.1 (mem_filter.1 h).1).2⟩
  have split := card_filter_add_card_filter_not (s := crossSets adj x) (fun S => S ∈ transSets adj)
  rw [e₂] at split
  have hn : (crossSets adj x).Nonempty := by
    rw [← e]
    exact ⟨_, mem_filter.2 ⟨mem_univ _, sameProfile_image hσ B⟩⟩
  have hq : ((crossSets adj x).card : ℚ) ≠ 0 := by exact_mod_cast (card_pos.2 hn).ne'
  rw [typeFrac, e, ← cross_card hT hx, eq_sub_iff_add_eq, ← add_div, ← Nat.cast_add, split, div_self hq]

/-- The seventh type uses a split anchored triangle and the other six are unchanged. -/
def mixedLB (adj : Fin n → Fin n → Prop) (x : Fin n) (a : ℕ) : Option (Fin 6) → ℚ
  | none => 1 - ((cycAt adj x).card : ℚ) / ((a * (n - 1 - a) : ℕ) : ℚ)
  | some j => lbc adj x n a j

theorem weighted_mixed {x : Fin n} {a : ℕ} (hT : IsTournament adj) (hx : outdeg adj x = a)
    (lab : Fin n → Fin 3)
    (hlab : ∀ c, (univ.filter fun v => lab v = c).card = ![1, a, n - 1 - a] c)
    (hcanon : ∀ c, (univ.filter fun v => labels n a v = c).card = ![1, a, n - 1 - a] c)
    (bs : List (Finset (Fin n))) (hbs : bs.Pairwise fun B C => (B ∩ C).card ≤ 1)
    (hp : mixedOK lab bs = true) :
    ∃ P, IsPacking adj P ∧ ∑ j, (mixedWeight lab bs j : ℚ) * mixedLB adj x a j ≤ (P.card : ℚ) := by
  apply weighted_boundWith hT hx lab hlab hcanon bs hbs (mixedCode lab) mixedProfile (mixedLB adj x a)
  · exact fun B hB => of_decide_eq_true (List.all_eq_true.mp hp B hB)
  · intro σ hσ B j hprof
    cases j with
    | none => exact (mixed_frac hT hx σ hσ B hprof).ge
    | some j => exact frac_ge_lbc hT hx σ hσ B j hprof

end
end Tuza32.Finite
