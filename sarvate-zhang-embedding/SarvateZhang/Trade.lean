module

public import SarvateZhang.Transport

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The triangle trade

On six distinct points a, b, c, x, y, z the four triangles axy, byz, czx, abc are replaced by
the three triangles xac, yab, zbc. Every pair keeps its multiplicity except xy, yz, zx, which
each lose exactly one block.
-/

@[expose] public section

namespace SarvateZhang

variable {V : Type*} [DecidableEq V]

/-- The four triangles removed by the trade. -/
def tradeOld (a b c x y z : V) : Blocks V :=
  {{a, x, y}, {b, y, z}, {c, z, x}, {a, b, c}}

/-- The three triangles added by the trade. -/
def tradeNew (a b c x y z : V) : Blocks V :=
  {{x, a, c}, {y, a, b}, {z, b, c}}

/-- One on the three freed pairs xy, yz, zx (either order), zero elsewhere. -/
def tradeFreed (x y z p q : V) : ℕ :=
  if (p = x ∧ q = y) ∨ (p = y ∧ q = x) ∨ (p = y ∧ q = z) ∨ (p = z ∧ q = y) ∨
      (p = z ∧ q = x) ∨ (p = x ∧ q = z) then 1 else 0

private def oldSix : Blocks (Fin 6) := {{0, 3, 4}, {1, 4, 5}, {2, 5, 3}, {0, 1, 2}}

private def newSix : Blocks (Fin 6) := {{3, 0, 2}, {4, 0, 1}, {5, 1, 2}}

private theorem six_old_triple : IsTripleSystem oldSix := by unfold IsTripleSystem; decide +kernel

private theorem six_new_triple : IsTripleSystem newSix := by unfold IsTripleSystem; decide +kernel

private theorem six_spec : ∀ p q : Fin 6, p ≠ q →
    pairMultiplicity oldSix p q = pairMultiplicity newSix p q + tradeFreed 3 4 5 p q := by
  decide +kernel

private theorem tradeFreed_emb (f : Fin 6 ↪ V) (i j : Fin 6) :
    tradeFreed (f 3) (f 4) (f 5) (f i) (f j) = tradeFreed 3 4 5 i j := by
  simp only [tradeFreed, f.injective.eq_iff]

private theorem tradeFreed_eq_zero_of_left {x y z p : V} (hx : p ≠ x) (hy : p ≠ y)
    (hz : p ≠ z) (q : V) : tradeFreed x y z p q = 0 := by
  simp [tradeFreed, hx, hy, hz]

theorem tradeFreed_comm (x y z p q : V) : tradeFreed x y z p q = tradeFreed x y z q p := by
  unfold tradeFreed
  congr 1
  apply propext
  tauto

private theorem spec_emb (f : Fin 6 ↪ V) {p q : V} (hpq : p ≠ q) :
    pairMultiplicity (oldSix.map (Finset.map f)) p q =
      pairMultiplicity (newSix.map (Finset.map f)) p q + tradeFreed (f 3) (f 4) (f 5) p q := by
  by_cases hp : p ∈ Set.range f
  · by_cases hq : q ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hp
      obtain ⟨j, rfl⟩ := hq
      rw [pairMultiplicity_map, pairMultiplicity_map, tradeFreed_emb]
      exact six_spec i j (fun h => hpq (congrArg f h))
    · have hne : ∀ k, q ≠ f k := fun k h => hq ⟨k, h.symm⟩
      rw [pairMultiplicity_comm _ p q, pairMultiplicity_comm _ p q,
        pairMultiplicity_map_of_not_mem_range _ _ hq, pairMultiplicity_map_of_not_mem_range _ _ hq,
        tradeFreed_comm, tradeFreed_eq_zero_of_left (hne 3) (hne 4) (hne 5)]
  · have hne : ∀ k, p ≠ f k := fun k h => hp ⟨k, h.symm⟩
    rw [pairMultiplicity_map_of_not_mem_range _ _ hp, pairMultiplicity_map_of_not_mem_range _ _ hp,
      tradeFreed_eq_zero_of_left (hne 3) (hne 4) (hne 5)]

/-- The six points as an embedding of `Fin 6`. -/
private def sixEmb {a b c x y z : V} (h : [a, b, c, x, y, z].Nodup) : Fin 6 ↪ V :=
  ⟨![a, b, c, x, y, z], by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at h
    obtain ⟨⟨hab, hac, hax, hay, haz⟩, ⟨hbc, hbx, hby, hbz⟩, ⟨hcx, hcy, hcz⟩, ⟨hxy, hxz⟩, hyz⟩ := h
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩

private theorem old_eq {a b c x y z : V} (h : [a, b, c, x, y, z].Nodup) :
    tradeOld a b c x y z = oldSix.map (Finset.map (sixEmb h)) := by
  simp [tradeOld, oldSix, sixEmb, Finset.map_insert, Finset.map_singleton]

private theorem new_eq {a b c x y z : V} (h : [a, b, c, x, y, z].Nodup) :
    tradeNew a b c x y z = newSix.map (Finset.map (sixEmb h)) := by
  simp [tradeNew, newSix, sixEmb, Finset.map_insert, Finset.map_singleton]

theorem isTripleSystem_tradeOld {a b c x y z : V} (h : [a, b, c, x, y, z].Nodup) :
    IsTripleSystem (tradeOld a b c x y z) := by
  rw [old_eq h, isTripleSystem_map]
  exact six_old_triple

theorem isTripleSystem_tradeNew {a b c x y z : V} (h : [a, b, c, x, y, z].Nodup) :
    IsTripleSystem (tradeNew a b c x y z) := by
  rw [new_eq h, isTripleSystem_map]
  exact six_new_triple

/-- The trade identity: the old triangles cover every pair as often as the new ones, plus one
on each of xy, yz, zx. -/
theorem pairMultiplicity_tradeOld {a b c x y z : V} (h : [a, b, c, x, y, z].Nodup)
    {p q : V} (hpq : p ≠ q) :
    pairMultiplicity (tradeOld a b c x y z) p q =
      pairMultiplicity (tradeNew a b c x y z) p q + tradeFreed x y z p q := by
  rw [old_eq h, new_eq h]
  exact spec_emb (sixEmb h) hpq

/-- Every pair other than xy, yz, zx keeps its multiplicity. -/
theorem pairMultiplicity_tradeNew_of_not_freed {a b c x y z : V}
    (h : [a, b, c, x, y, z].Nodup) {p q : V} (hpq : p ≠ q) (hf : tradeFreed x y z p q = 0) :
    pairMultiplicity (tradeNew a b c x y z) p q = pairMultiplicity (tradeOld a b c x y z) p q := by
  rw [pairMultiplicity_tradeOld h hpq, hf, add_zero]

theorem tradeFreed_xy (x y z : V) : tradeFreed x y z x y = 1 := by simp [tradeFreed]

theorem tradeFreed_yz (x y z : V) : tradeFreed x y z y z = 1 := by simp [tradeFreed]

theorem tradeFreed_zx (x y z : V) : tradeFreed x y z z x = 1 := by simp [tradeFreed]

/-- Adding the trade to a rest R: R + new covers every pair as R + old does, minus the freed
pairs. -/
theorem pairMultiplicity_add_trade {a b c x y z : V} (h : [a, b, c, x, y, z].Nodup)
    (R : Blocks V) {p q : V} (hpq : p ≠ q) :
    pairMultiplicity (R + tradeNew a b c x y z) p q + tradeFreed x y z p q =
      pairMultiplicity (R + tradeOld a b c x y z) p q := by
  rw [pairMultiplicity_add, pairMultiplicity_add, pairMultiplicity_tradeOld h hpq, add_assoc]

/-- Applying the trade inside a block multiset D that contains the four old triangles. -/
theorem pairMultiplicity_applyTrade {a b c x y z : V} (h : [a, b, c, x, y, z].Nodup)
    {D : Blocks V} (hD : tradeOld a b c x y z ≤ D) {p q : V} (hpq : p ≠ q) :
    pairMultiplicity (D - tradeOld a b c x y z + tradeNew a b c x y z) p q +
      tradeFreed x y z p q = pairMultiplicity D p q := by
  have he := pairMultiplicity_add_trade h (D - tradeOld a b c x y z) hpq
  rwa [tsub_add_cancel_of_le hD] at he

theorem IsTripleSystem.applyTrade {a b c x y z : V} (h : [a, b, c, x, y, z].Nodup)
    {D : Blocks V} (hD : IsTripleSystem D) :
    IsTripleSystem (D - tradeOld a b c x y z + tradeNew a b c x y z) :=
  (hD.of_le tsub_le_self).add (isTripleSystem_tradeNew h)

#print axioms isTripleSystem_tradeOld
#print axioms isTripleSystem_tradeNew
#print axioms pairMultiplicity_tradeOld
#print axioms pairMultiplicity_tradeNew_of_not_freed
#print axioms pairMultiplicity_add_trade
#print axioms pairMultiplicity_applyTrade
#print axioms IsTripleSystem.applyTrade
#print axioms tradeFreed_comm

end SarvateZhang
