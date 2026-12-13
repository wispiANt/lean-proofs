module

public import SarvateZhang.RegularResidual
public import SarvateZhang.Cyclic
import all SarvateZhang.RegularResidual

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

section

variable {V W : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] [DecidableEq W]

/-- Route each edge of an involution through a specified new point, once
per unoriented edge. Fixed points contribute no block. -/
private def matchingCopy (u : W) (p : Equiv.Perm V) : Blocks (V ⊕ W) :=
  (Finset.univ.filter (fun x => x < p x)).val.map (factorBlock u p)

private theorem matchingCopy_isTripleSystem (u : W) (p : Equiv.Perm V) :
    IsTripleSystem (matchingCopy u p) := by
  apply isTripleSystem_iff_mem.mpr
  intro T hT
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hT
  have hlt : x < p x := (Finset.mem_filter.mp hx).2
  rw [factorBlock, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp
  · simp [ne_of_lt hlt]

private theorem matchingCopy_count (u : W) (p : Equiv.Perm V) (x y : V ⊕ W) :
    pairMultiplicity (matchingCopy u p) x y =
      ∑ z : V, (if z < p z ∧ x ∈ factorBlock u p z ∧ y ∈ factorBlock u p z then 1 else 0) := by
  unfold pairMultiplicity matchingCopy
  rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val,
    Finset.filter_filter]
  simp only [Function.comp_apply, Finset.card_filter]

private theorem matchingCopy_old (u : W) (p : Equiv.Perm V) (hp : Function.Involutive p)
    {x y : V} (hne : x ≠ y) :
    pairMultiplicity (matchingCopy u p) (.inl x) (.inl y) = if p x = y then 1 else 0 := by
  rw [matchingCopy_count]
  have hcase (z : V) : z < p z ∧ (x = z ∨ x = p z) ∧ (y = z ∨ y = p z) ↔
      (z = x ∧ x < y ∧ p x = y) ∨ (z = y ∧ y < x ∧ p x = y) := by
    constructor
    · rintro ⟨hz, hx | hx, hy | hy⟩
      · exact (hne (hx.trans hy.symm)).elim
      · exact Or.inl ⟨hx.symm, by simpa [hx, hy] using hz, by rw [hx, hy]⟩
      · refine Or.inr ⟨hy.symm, by simpa [hx, hy] using hz, ?_⟩
        rw [hx, hp z, hy]
      · exact (hne (hx.trans hy.symm)).elim
    · rintro (⟨rfl, hl, hp'⟩ | ⟨rfl, hl, hp'⟩)
      · exact ⟨by simpa [hp'] using hl, Or.inl rfl, Or.inr hp'.symm⟩
      · have h : p z = x := hp' ▸ hp x
        exact ⟨by simpa [h] using hl, Or.inr h.symm, Or.inl rfl⟩
  simp only [factorBlock, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
    Sum.inl_ne_inr, or_false, hcase]
  rcases lt_or_gt_of_ne hne with h | h
  · have hn := not_lt_of_ge h.le
    simp [h, hn, ite_and]
  · have hn := not_lt_of_ge h.le
    simp [h, hn, ite_and]

private theorem matchingCopy_mixed (u w : W) (p : Equiv.Perm V) (hp : Function.Involutive p)
    (x : V) :
    pairMultiplicity (matchingCopy u p) (.inl x) (.inr w) =
      if w = u ∧ p x ≠ x then 1 else 0 := by
  rw [matchingCopy_count]
  by_cases hu : w = u
  · subst w
    have hcase (z : V) : z < p z ∧ (x = z ∨ x = p z) ↔
        (z = x ∧ x < p x) ∨ (z = p x ∧ p x < x) := by
      constructor
      · rintro ⟨hz, hz' | hz'⟩
        · exact Or.inl ⟨hz'.symm, by simpa [hz'] using hz⟩
        · exact Or.inr ⟨by rw [hz', hp z], by simpa [hz', hp z] using hz⟩
      · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
        · exact ⟨h, Or.inl rfl⟩
        · exact ⟨by simpa only [hp x] using h, Or.inr (hp x).symm⟩
    simp only [factorBlock, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
      Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, or_false, false_or, and_true, hcase, true_and]
    rcases lt_trichotomy x (p x) with h | h | h
    · simp [h, not_lt_of_ge h.le, (ne_of_lt h).symm]
    · rw [← h]
      simp
    · simp [h, not_lt_of_ge h.le, ne_of_lt h]
  · simp [factorBlock, hu]

private theorem matchingCopy_new (u : W) (p : Equiv.Perm V) {x y : W} (hxy : x ≠ y) :
    pairMultiplicity (matchingCopy u p) (.inr x) (.inr y) = 0 := by
  rw [matchingCopy_count]
  simp [factorBlock, show ¬ (x = u ∧ y = u) from fun h => hxy (h.1.trans h.2.symm)]

end

section

variable {V W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W] [LinearOrder W]

private def matchingAnchorBlock (hub : W → V) (p : Equiv.Perm W) (y : W) :
    Finset (V ⊕ W) := {.inl (hub y), .inr y, .inr (p y)}

private def matchingAnchors (hub : W → V) (p : Equiv.Perm W) : Blocks (V ⊕ W) :=
  (Finset.univ.filter (fun y => y < p y)).val.map (matchingAnchorBlock hub p)

private theorem matchingAnchors_isTripleSystem (hub : W → V) (p : Equiv.Perm W) :
    IsTripleSystem (matchingAnchors hub p) := by
  apply isTripleSystem_iff_mem.mpr
  intro T hT
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hT
  have hlt : y < p y := (Finset.mem_filter.mp hy).2
  rw [matchingAnchorBlock, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [ne_of_lt hlt]
  · simp

private theorem matchingAnchors_count (hub : W → V) (p : Equiv.Perm W) (x y : V ⊕ W) :
    pairMultiplicity (matchingAnchors hub p) x y =
      ∑ z : W, (if z < p z ∧ x ∈ matchingAnchorBlock hub p z ∧ y ∈ matchingAnchorBlock hub p z then 1 else 0) := by
  unfold pairMultiplicity matchingAnchors
  rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val,
    Finset.filter_filter]
  simp only [Function.comp_apply, Finset.card_filter]

private theorem matchingAnchors_old (hub : W → V) (p : Equiv.Perm W) {x y : V} (hxy : x ≠ y) :
    pairMultiplicity (matchingAnchors hub p) (.inl x) (.inl y) = 0 := by
  rw [matchingAnchors_count]
  simp only [matchingAnchorBlock, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
    Sum.inl_ne_inr, or_false]
  refine Finset.sum_eq_zero fun z _ => ite_eq_right ?_
  exact fun h => hxy (h.2.1.trans h.2.2.symm)

private theorem matchingAnchors_new (hub : W → V) (p : Equiv.Perm W) (hp : Function.Involutive p)
    {x y : W} (hxy : x ≠ y) :
    pairMultiplicity (matchingAnchors hub p) (.inr x) (.inr y) = if p x = y then 1 else 0 := by
  rw [matchingAnchors_count]
  have h := matchingCopy_old (u := ()) p hp hxy
  rw [matchingCopy_count] at h
  simpa only [matchingAnchorBlock, factorBlock, Finset.mem_insert, Finset.mem_singleton,
    Sum.inl.injEq, Sum.inr.injEq, Sum.inr_ne_inl, Sum.inl_ne_inr, or_false, false_or] using h

private theorem matchingAnchors_mixed (hub : W → V) (p : Equiv.Perm W) (hp : Function.Involutive p)
    (hfix : ∀ x, p x ≠ x) (hhub : ∀ x, hub (p x) = hub x) (x : V) (y : W) :
    pairMultiplicity (matchingAnchors hub p) (.inl x) (.inr y) = if x = hub y then 1 else 0 := by
  rw [matchingAnchors_count]
  have hv := matchingCopy_mixed (u := ()) (w := ()) p hp y
  rw [matchingCopy_count] at hv
  simp only [factorBlock, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
    Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, or_false, false_or, and_true, hfix y, not_false_eq_true,
    ite_true] at hv
  have he (z : W) : (z < p z ∧ x = hub z ∧ (y = z ∨ y = p z)) ↔
      x = hub y ∧ (z < p z ∧ (y = z ∨ y = p z)) := by
    constructor
    · rintro ⟨hz, hx, rfl | rfl⟩
      · exact ⟨hx, hz, Or.inl rfl⟩
      · exact ⟨by rw [hhub]; exact hx, hz, Or.inr rfl⟩
    · rintro ⟨hx, hz, rfl | rfl⟩
      · exact ⟨hz, hx, Or.inl rfl⟩
      · exact ⟨hz, by rwa [hhub] at hx, Or.inr rfl⟩
  simp only [matchingAnchorBlock, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
    Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, or_false, false_or, he]
  by_cases hx : x = hub y
  · simpa [hx, hfix y] using hv
  · simp [hx]

end

/-- The index-three matching fill once the old triples and near-matchings
have been placed. Each missing incidence at a hub is supplied by the
triangle on its new matching edge. -/
theorem localMatchingThree_of_seed {n s : ℕ}
    (T : Blocks (Fin n)) (hT : IsTripleSystem T)
    (p : Equiv.Perm (Fin s)) (hp : Function.Involutive p) (hfix : ∀ y, p y ≠ y)
    (hub : Fin s → Fin n) (hhub : ∀ y, hub (p y) = hub y)
    (F : Fin s → Equiv.Perm (Fin n)) (hF : ∀ y, Function.Involutive (F y))
    (hFfix : ∀ y x, F y x = x ↔ x = hub y)
    (G : Fin n → Fin n → ℕ) (hG : MG.IsMultigraph G) (hdeg : ∀ x, MG.deg G x = 2 * s)
    (hold : ∀ {x y : Fin n}, x ≠ y → pairMultiplicity T x y +
      (∑ w, (if F w x = y then 1 else 0)) + G x y = 3) :
    ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill 3 (fun x y => if p x = y then 1 else 0) B := by
  let C (y : Fin s) := matchingCopy y (F y)
  let H := matchingAnchors hub p
  let D := liftOld T + (∑ y, C y) + H
  have hD : IsTripleSystem D := ((isTripleSystem_liftOld hT).add
    (isTripleSystem_sum Finset.univ C fun y _ => matchingCopy_isTripleSystem y (F y))).add
    (matchingAnchors_isTripleSystem hub p)
  have hsum (x y : Fin n ⊕ Fin s) :
      pairMultiplicity D x y = pairMultiplicity (liftOld T) x y +
        (∑ u, pairMultiplicity (C u) x y) + pairMultiplicity H x y := by
    rw [show D = liftOld T + (∑ y, C y) + H from rfl,
      pairMultiplicity_add, pairMultiplicity_add, pairMultiplicity_sum]
  apply exists_localFill_of_regularResidual (by decide) D hD G hG hdeg
  · intro x y hxy
    rw [hsum, liftOld_inl, show pairMultiplicity H (.inl x) (.inl y) = 0 from matchingAnchors_old hub p hxy]
    simp only [C, matchingCopy_old _ _ (hF _) hxy, add_zero]
    exact hold hxy
  · intro x y
    rw [hsum, liftOld_inl_inr, zero_add,
      show pairMultiplicity H (.inl x) (.inr y) = _ from matchingAnchors_mixed hub p hp hfix hhub x y]
    simp only [C, matchingCopy_mixed _ _ _ (hF _) x, ne_eq, hFfix]
    by_cases h : x = hub y
    · simp [h]
    · have hsum' : (∑ u : Fin s, (if y = u ∧ x ≠ hub u then 1 else 0 : ℕ)) = 1 := by
        rw [Finset.sum_eq_single y]
        · simp [h]
        · intro u _ hu
          simp [Ne.symm hu]
        · simp
      rw [hsum']
      simp [h]
  · intro x y hxy
    rw [hsum, liftOld_inr_left, zero_add, show pairMultiplicity H (.inr x) (.inr y) = _ from
      matchingAnchors_new hub p hp hxy]
    simp [C, matchingCopy_new _ _ hxy]

/-- Compute the residual directly from the old-only packing and routed
near-matchings. The degree identity means that two incidences remain
available at every old point for each new point. -/
theorem localMatchingThree_of_old_seed {n s : ℕ}
    (T : Blocks (Fin n)) (hT : IsTripleSystem T)
    (p : Equiv.Perm (Fin s)) (hp : Function.Involutive p) (hfix : ∀ y, p y ≠ y)
    (hub : Fin s → Fin n) (hhub : ∀ y, hub (p y) = hub y)
    (F : Fin s → Equiv.Perm (Fin n)) (hF : ∀ y, Function.Involutive (F y))
    (hFfix : ∀ y x, F y x = x ↔ x = hub y)
    (hcap : ∀ {x y : Fin n}, x ≠ y → pairMultiplicity T x y +
      (∑ w, (if F w x = y then 1 else 0)) ≤ 3)
    (hcount : ∀ x : Fin n, (∑ y : Fin n, if x = y then 0 else pairMultiplicity T x y) +
      (∑ w : Fin s, (if x = hub w then 0 else 1)) + 2 * s = 3 * (n - 1)) :
    ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill 3 (fun x y => if p x = y then 1 else 0) B := by
  let C (x y : Fin n) := pairMultiplicity T x y + ∑ w, (if F w x = y then 1 else 0 : ℕ)
  let G (x y : Fin n) := if x = y then 0 else 3 - C x y
  have hC (x y : Fin n) : C x y = C y x := by
    simp only [C, pairMultiplicity_comm T x y]
    congr 1
    apply Finset.sum_congr rfl
    intro w _
    apply if_congr _ rfl rfl
    exact ⟨fun h => h ▸ hF w x, fun h => h ▸ hF w y⟩
  have hG : MG.IsMultigraph G :=
    ⟨fun x y => by
      by_cases h : x = y
      · subst y
        rfl
      · simp [G, h, Ne.symm h, hC x y],
      fun x => by simp [G]⟩
  have hdeg (x : Fin n) : MG.deg G x = 2 * s := by
    have hpair : (∑ y : Fin n, (G x y + (if x = y then 0 else C x y))) =
        ∑ y : Fin n, if x = y then 0 else 3 := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : x = y
      · simp [G, h]
      · have hc : C x y ≤ 3 := hcap h
        simp [G, h, Nat.sub_add_cancel hc]
    have hall : (∑ y : Fin n, if x = y then 0 else (3 : ℕ)) = 3 * (n - 1) := by
      calc
        _ = ∑ _y ∈ (Finset.univ : Finset (Fin n)).erase x, 3 := by
          rw [← Finset.filter_ne', Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro y _
          by_cases h : x = y <;> simp [h, eq_comm]
        _ = _ := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
    rw [Finset.sum_add_distrib, hall] at hpair
    have hsplit (y : Fin n) :
        (if x = y then 0 else C x y) = (if x = y then 0 else pairMultiplicity T x y) +
          ∑ w : Fin s, (if x = y then 0 else if F w x = y then 1 else 0) := by
      by_cases h : x = y <;> simp [C, h]
    simp only [hsplit, Finset.sum_add_distrib] at hpair
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun y w => if x = y then 0 else if F w x = y then (1 : ℕ) else 0)] at hpair
    have hrows (w : Fin s) : (∑ y : Fin n, if x = y then 0 else if F w x = y then (1 : ℕ) else 0) =
        if x = hub w then 0 else 1 := by
      rw [Finset.sum_eq_single (F w x)]
      · simp only [ite_true, eq_comm (a := x) (b := F w x), hFfix]
      · intro y _ hy
        simp [Ne.symm hy]
      · simp
    simp only [hrows] at hpair
    have hh := hcount x
    change (∑ y, G x y) = 2 * s
    omega
  refine localMatchingThree_of_seed T hT p hp hfix hub hhub F hF hFfix G hG hdeg ?_
  intro x y hxy
  have hc : C x y ≤ 3 := hcap hxy
  change C x y + G x y = 3
  simp [G, hxy, Nat.add_sub_of_le hc]

#print axioms localMatchingThree_of_seed
#print axioms localMatchingThree_of_old_seed

end SarvateZhang
