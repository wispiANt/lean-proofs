module

public import SarvateZhang.DoubleEdgeCore
public import SarvateZhang.EmptyLayer
import all SarvateZhang.Cyclic

@[expose] public section

namespace SarvateZhang

open scoped BigOperators

/-- Complete the doubled-edge core with old-only triples and whole cyclic
difference copies. The core spends two units on the first two classes, and
two incidences at each old point on each of the two new endpoints. -/
theorem assembleAnchoredDoubleEdge {n s k : ℕ} [NeZero n] [NeZero s]
    (hn : 5 ≤ n) (hn5 : n % 6 = 5) (hs : 2 ≤ s)
    {T : Blocks (ZMod n)} (hT : IsTripleSystem T)
    (f : ℕ → ℕ) (hTcount : ∀ x y : ZMod n, x ≠ y →
      pairMultiplicity T x y = ∑ d ∈ Finset.Icc 1 ((n - 1) / 2), f d * diffCount (d : ZMod n) x y)
    {I : Type*} [Fintype I] (w : I → Fin s) (c : I → ℕ)
    (hc : ∀ i, c i ∈ Finset.Icc 1 ((n - 1) / 2))
    (hclass : ∀ d ∈ Finset.Icc 1 ((n - 1) / 2),
      f d + (Finset.univ.filter fun i => c i = d).card + (if d = 1 ∨ d = 2 then 2 else 0) = k)
    (hnew : ∀ y, 2 * (Finset.univ.filter fun i => w i = y).card +
      (if y = 0 ∨ y = 1 then 2 else 0) = k) :
    ∃ D : Blocks (Fin n ⊕ Fin s), IsLocalFill k (doubleEdgeQuota 0 1) D ∧
      ({.inl 0, .inr 0, .inr 1} : Finset (Fin n ⊕ Fin s)) ∈ D ∧
      ({.inl 0, .inl 1, .inl 2} : Finset (Fin n ⊕ Fin s)) ∈ D := by
  classical
  let C := copyFill w (fun i => (c i : ZMod n))
  let D := liftOld T + C + doubleEdgeCore n s
  have hcz (i : I) : (c i : ZMod n) ≠ 0 := by
    have hci := Finset.mem_Icc.mp (hc i)
    exact zmod_natCast_ne_zero hci.1 (by omega)
  have hD : IsTripleSystem D :=
    ((isTripleSystem_liftOld hT).add (isTripleSystem_copyFill w _ hcz)).add
      (doubleEdgeCore_isTripleSystem hn hs)
  let S := Finset.Icc 1 ((n - 1) / 2)
  have hfirst : ({1, 2} : Finset ℕ) ⊆ S := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Finset.mem_Icc]
    omega
  have hcoreWeight (x y : ZMod n) : 2 * (diffCount 1 x y + diffCount 2 x y) =
      ∑ d ∈ S, (if d = 1 ∨ d = 2 then 2 else 0) * diffCount (d : ZMod n) x y := by
    rw [show (∑ d ∈ S, (if d = 1 ∨ d = 2 then 2 else 0) * diffCount (d : ZMod n) x y) =
        2 * ∑ d ∈ S, (if d ∈ ({1, 2} : Finset ℕ) then 1 else 0) * diffCount (d : ZMod n) x y by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      by_cases h : d = 1 ∨ d = 2 <;> simp [h, Finset.mem_insert]]
    rw [← sum_indicator_classes _ _ hfirst]
    simp
  have hOld (x y : ZMod n) (hxy : x ≠ y) :
      pairMultiplicity D (.inl x) (.inl y) = k := by
    dsimp only [D, C]
    rw [pairMultiplicity_add, pairMultiplicity_add, liftOld_inl, hTcount x y hxy,
      copyFill_old _ _ hxy, sum_fiber c S hc (fun d => diffCount (d : ZMod n) x y), doubleEdgeCore_old hn hn5 hxy, hcoreWeight,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have he : (∑ d ∈ S,
        (f d * diffCount (d : ZMod n) x y +
          (Finset.univ.filter fun i => c i = d).card * diffCount (d : ZMod n) x y +
          (if d = 1 ∨ d = 2 then 2 else 0) * diffCount (d : ZMod n) x y)) =
        ∑ d ∈ S, k * diffCount (d : ZMod n) x y := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [← add_mul, ← add_mul, hclass d hd]
    rw [he, ← Finset.mul_sum, sum_diffCount_odd (by omega) hxy, mul_one]
  have hMixed (x : ZMod n) (y : Fin s) :
      pairMultiplicity D (.inl x) (.inr y) = k := by
    dsimp only [D, C]
    rw [pairMultiplicity_add, pairMultiplicity_add, liftOld_inl_inr, zero_add,
      copyFill_mixed _ _ hcz, doubleEdgeCore_mixed hn hn5 hs, hnew y]
  have hNew (x y : Fin s) (hxy : x ≠ y) :
      pairMultiplicity D (.inr x) (.inr y) = doubleEdgeQuota 0 1 x y := by
    dsimp only [D, C]
    rw [pairMultiplicity_add, pairMultiplicity_add, liftOld_inr_left, copyFill_new _ _ hxy,
      zero_add, zero_add, doubleEdgeCore_new hxy]
  let e : (ZMod n ⊕ Fin s) ≃ (Fin n ⊕ Fin s) :=
    Equiv.sumCongr (ZMod.finEquiv n).symm.toEquiv (Equiv.refl _)
  have ha : ({.inl 0, .inr 0, .inr 1} : Finset (ZMod n ⊕ Fin s)) ∈ D :=
    Multiset.mem_add.mpr (Or.inr doubleEdgeCore_contains_anchor)
  have ht : ({.inl 0, .inl 1, .inl 2} : Finset (ZMod n ⊕ Fin s)) ∈ D :=
    Multiset.mem_add.mpr (Or.inr doubleEdgeCore_contains_triangle)
  refine ⟨D.map (Finset.map e.toEmbedding), ⟨(isTripleSystem_map _ _).mpr hD, ?_⟩, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    have hne : x ≠ y := fun h => hxy (congrArg e h)
    change pairMultiplicity (D.map (Finset.map e.toEmbedding)) (e.toEmbedding x) (e.toEmbedding y) = _
    rw [pairMultiplicity_map]
    cases x with
    | inl x =>
      cases y with
      | inl y => exact hOld x y (fun h => hne (congrArg Sum.inl h))
      | inr y => exact hMixed x y
    | inr x =>
      cases y with
      | inl y => exact (pairMultiplicity_comm D ..).trans (hMixed y x)
      | inr y => exact hNew x y (fun h => hne (congrArg Sum.inr h))
  · exact Multiset.mem_map.mpr ⟨_, ha, by simp [e]⟩
  · apply Multiset.mem_map.mpr
    refine ⟨_, ht, ?_⟩
    have h2 : (ZMod.finEquiv n).symm (2 : ZMod n) = (2 : Fin n) := by
      cases n with
      | zero => omega
      | succ n => rfl
    simp [e, h2]

#print axioms assembleAnchoredDoubleEdge

end SarvateZhang
