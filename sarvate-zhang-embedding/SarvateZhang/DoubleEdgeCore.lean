module

public import SarvateZhang.ConsecutiveCore
public import SarvateZhang.LocalTrade

@[expose] public section

namespace SarvateZhang

variable {n s : ℕ} [NeZero n] [NeZero s]

def doubleAnchor : Finset (ZMod n ⊕ Fin s) :=
  {.inl 0, .inr 0, .inr 1}

/-- The part of the doubled-edge fill supported on the first two old
difference classes and the two new endpoints. -/
def doubleEdgeCore (n s : ℕ) [NeZero n] [NeZero s] : Blocks (ZMod n ⊕ Fin s) :=
  2 • liftOld (consecutiveTriangles n) + consecutiveResidual n 0 +
    consecutiveResidual n 1 + 2 • ({doubleAnchor} : Blocks (ZMod n ⊕ Fin s))

private theorem zero_ne_one_fin (hs : 2 ≤ s) : (0 : Fin s) ≠ 1 := by
  intro h
  have he := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (by omega : 1 < s)] at he

theorem doubleEdgeCore_isTripleSystem (hn : 5 ≤ n) (hs : 2 ≤ s) :
    IsTripleSystem (doubleEdgeCore n s) := by
  unfold doubleEdgeCore
  refine (((isTripleSystem_liftOld (isTripleSystem_consecutiveTriangles hn)).nsmul 2).add
    (isTripleSystem_consecutiveResidual (by omega) 0) |>.add
    (isTripleSystem_consecutiveResidual (by omega) 1)).add (?_)
  apply IsTripleSystem.nsmul
  apply isTripleSystem_iff_mem.mpr
  intro t ht
  obtain rfl := Multiset.mem_singleton.mp ht
  simp [doubleAnchor, Finset.card_insert_of_notMem, zero_ne_one_fin hs]

theorem doubleEdgeCore_old (hn : 5 ≤ n) (hn5 : n % 6 = 5) {x y : ZMod n} (hxy : x ≠ y) :
    pairMultiplicity (doubleEdgeCore n s) (.inl x) (.inl y) = 2 * (diffCount 1 x y + diffCount 2 x y) := by
  have h0 := consecutiveCore_old hn hn5 (W := Fin s) 0 hxy
  have h1 := consecutiveCore_old hn hn5 (W := Fin s) 1 hxy
  rw [doubleEdgeCore, pairMultiplicity_add, pairMultiplicity_add, pairMultiplicity_add,
    pairMultiplicity_nsmul, liftOld_inl, pairMultiplicity_nsmul]
  have hAnchor : pairMultiplicity ({doubleAnchor} : Blocks (ZMod n ⊕ Fin s)) (.inl x) (.inl y) = 0 := by
    simp only [pairMultiplicity, Multiset.filter_singleton, doubleAnchor, Finset.mem_insert,
      Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false]
    rw [ite_eq_right (fun h => hxy (h.1.trans h.2.symm))]
    rfl
  rw [hAnchor]
  omega

theorem doubleEdgeCore_mixed (hn : 5 ≤ n) (hn5 : n % 6 = 5) (hs : 2 ≤ s)
    (x : ZMod n) (y : Fin s) :
    pairMultiplicity (doubleEdgeCore n s) (.inl x) (.inr y) =
      if y = 0 ∨ y = 1 then 2 else 0 := by
  rw [doubleEdgeCore, pairMultiplicity_add, pairMultiplicity_add, pairMultiplicity_add,
    pairMultiplicity_nsmul, liftOld_inl_inr, pairMultiplicity_nsmul,
    pairMultiplicity_consecutiveResidual_mixed (by omega) hn5,
    pairMultiplicity_consecutiveResidual_mixed (by omega) hn5]
  simp only [pairMultiplicity, Multiset.filter_singleton, doubleAnchor, Finset.mem_insert,
    Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or]
  split_ifs <;> simp_all [zero_ne_one_fin hs]

theorem doubleEdgeCore_new {x y : Fin s} (hxy : x ≠ y) :
    pairMultiplicity (doubleEdgeCore n s) (.inr x) (.inr y) = doubleEdgeQuota 0 1 x y := by
  rw [doubleEdgeCore, pairMultiplicity_add, pairMultiplicity_add, pairMultiplicity_add,
    pairMultiplicity_nsmul, liftOld_inr_left, pairMultiplicity_nsmul,
    pairMultiplicity_consecutiveResidual_new _ hxy, pairMultiplicity_consecutiveResidual_new _ hxy]
  simp only [pairMultiplicity, Multiset.filter_singleton, doubleAnchor, Finset.mem_insert,
    Finset.mem_singleton, Sum.inr.injEq, reduceCtorEq, false_or, doubleEdgeQuota]
  split_ifs <;> simp_all <;> aesop

theorem doubleEdgeCore_contains_anchor :
    ({.inl 0, .inr 0, .inr 1} : Finset (ZMod n ⊕ Fin s)) ∈ doubleEdgeCore n s := by
  simp [doubleEdgeCore, doubleAnchor, Multiset.mem_add, two_nsmul]

theorem doubleEdgeCore_contains_triangle :
    ({.inl 0, .inl 1, .inl 2} : Finset (ZMod n ⊕ Fin s)) ∈ doubleEdgeCore n s := by
  unfold doubleEdgeCore
  apply Multiset.mem_add.mpr
  left
  apply Multiset.mem_add.mpr
  left
  apply Multiset.mem_add.mpr
  left
  rw [two_nsmul]
  apply Multiset.mem_add.mpr
  left
  apply Multiset.mem_map.mpr
  refine ⟨{0, 1, 2}, ?_, by simp⟩
  unfold consecutiveTriangles restrictedDevelopment
  apply Multiset.mem_map.mpr
  exact ⟨0, by simp, by simp [translate]⟩

#print axioms doubleEdgeCore_old
#print axioms doubleEdgeCore_mixed
#print axioms doubleEdgeCore_new

end SarvateZhang
