module

public import SarvateZhang.Alloc
public import SarvateZhang.ConsecutiveCore

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

section

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- Route an old edge through a new point. -/
def routeEdge (u : W) (e : V × V) : Finset (V ⊕ W) :=
  {.inl e.1, .inl e.2, .inr u}

def routeEdges (u : W) (E : Multiset (V × V)) : Blocks (V ⊕ W) :=
  E.map (routeEdge u)

def edgeDegree (E : Multiset (V × V)) (x : V) : ℕ :=
  (E.filter fun e => e.1 = x).card + (E.filter fun e => e.2 = x).card

@[simp] theorem edgeDegree_add (E F : Multiset (V × V)) (x : V) :
    edgeDegree (E + F) x = edgeDegree E x + edgeDegree F x := by
  simp only [edgeDegree, Multiset.filter_add, Multiset.card_add]
  ac_rfl

theorem edgeDegree_sub_add {E F : Multiset (V × V)} (h : F ≤ E) (x : V) :
    edgeDegree (E - F) x + edgeDegree F x = edgeDegree E x := by
  rw [← edgeDegree_add, Multiset.sub_add_cancel h]

theorem routeEdges_isTripleSystem (u : W) (E : Multiset (V × V))
    (hn : ∀ e ∈ E, e.1 ≠ e.2) : IsTripleSystem (routeEdges u E) := by
  apply isTripleSystem_iff_mem.mpr
  intro T hT
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hT
  simp [routeEdge, Finset.card_insert_of_notMem, hn e he]

theorem routeEdges_old (u : W) (E : Multiset (V × V)) {x y : V} (hxy : x ≠ y) :
    pairMultiplicity (routeEdges u E) (.inl x) (.inl y) = edgeMult E x y := by
  unfold pairMultiplicity routeEdges edgeMult
  rw [Multiset.filter_map, Multiset.card_map]
  congr 1
  apply Multiset.filter_congr
  rintro ⟨a,b⟩ _
  simp only [routeEdge, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
    Sum.inl_ne_inr, or_false, Function.comp_apply]
  constructor
  · rintro ⟨hx | hx, hy | hy⟩
    · exact (hxy (hx.trans hy.symm)).elim
    · exact Or.inl ⟨hx.symm, hy.symm⟩
    · exact Or.inr ⟨hy.symm, hx.symm⟩
    · exact (hxy (hx.trans hy.symm)).elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl,rfl⟩) <;> simp

theorem routeEdges_mixed (u v : W) (E : Multiset (V × V))
    (hn : ∀ e ∈ E, e.1 ≠ e.2) (x : V) :
    pairMultiplicity (routeEdges u E) (.inl x) (.inr v) =
      if v = u then edgeDegree E x else 0 := by
  induction E using Multiset.induction_on with
  | empty => simp [pairMultiplicity, routeEdges, edgeDegree]
  | cons e E ih =>
    have he : e.1 ≠ e.2 := hn e (by simp)
    have hE : ∀ e ∈ E, e.1 ≠ e.2 := fun a ha => hn a (by simp [ha])
    change pairMultiplicity (routeEdges u ({e} + E)) (.inl x) (.inr v) = _
    rw [show routeEdges u ({e} + E) = {routeEdge u e} + routeEdges u E by simp [routeEdges],
      pairMultiplicity_add, ih hE]
    have hd : edgeDegree (e ::ₘ E) x = edgeDegree {e} x + edgeDegree E x :=
      edgeDegree_add {e} E x
    rw [hd]
    obtain ⟨a,b⟩ := e
    simp only [pairMultiplicity, Multiset.filter_singleton, routeEdge, Finset.mem_insert,
      Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl,
      false_or, or_false] at *
    by_cases hv : v = u <;> by_cases hx : x = a <;> by_cases hy : x = b <;>
      simp [edgeDegree, hv, hx, hy, he, Ne.symm he, eq_comm] at * <;> omega

theorem routeEdges_new (u : W) (E : Multiset (V × V)) {x y : W} (hxy : x ≠ y) :
    pairMultiplicity (routeEdges u E) (.inr x) (.inr y) = 0 := by
  unfold pairMultiplicity routeEdges
  rw [Multiset.filter_map, Multiset.card_map]
  have he : E.filter (fun t => (Sum.inr x : V ⊕ W) ∈ routeEdge u t ∧ Sum.inr y ∈ routeEdge u t) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro t _
    simp [routeEdge, show ¬ (x = u ∧ y = u) from fun h => hxy (h.1.trans h.2.symm)]
  simpa only [Function.comp_apply, he, Multiset.card_zero]

/-- An alternating swap preserves all old edges and exchanges the
deficits at its two endpoints. -/
theorem swapRoutedDegrees (R S E O : Multiset (V × V)) (he : E ≤ S) (ho : O ≤ R)
    {a b : V} (hab : a ≠ b)
    (hR : ∀ x, edgeDegree R x = if x = a then 0 else 2)
    (hS : ∀ x, edgeDegree S x = if x = b then 0 else 2)
    (hPath : ∀ x, edgeDegree E x + (if x = b then 1 else 0) =
       edgeDegree O x + (if x = a then 1 else 0)) :
    let R' := R - O + E
    let S' := S - E + O
    R' + S' = R + S ∧
      (∀ x, edgeDegree R' x = if x = a ∨ x = b then 1 else 2) ∧
      (∀ x, edgeDegree S' x = if x = a ∨ x = b then 1 else 2) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = ((R - O) + O) + ((S - E) + E) := by ac_rfl
      _ = _ := by rw [Multiset.sub_add_cancel ho, Multiset.sub_add_cancel he]
  · intro x
    have h := edgeDegree_sub_add ho x
    rw [hR] at h
    have hh := hPath x
    rw [edgeDegree_add]
    by_cases ha : x = a <;> by_cases hb : x = b
    · exact (hab (ha.symm.trans hb)).elim
    all_goals simp [ha, hb, hab, Ne.symm hab] at h hh ⊢ <;> omega
  · intro x
    have h := edgeDegree_sub_add he x
    rw [hS] at h
    have hh := hPath x
    rw [edgeDegree_add]
    by_cases ha : x = a <;> by_cases hb : x = b
    · exact (hab (ha.symm.trans hb)).elim
    all_goals simp [ha, hb, hab, Ne.symm hab] at h hh ⊢ <;> omega

end

#print axioms swapRoutedDegrees

end SarvateZhang
