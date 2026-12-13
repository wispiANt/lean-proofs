module

public import SarvateZhang.Cyclic
import all SarvateZhang.Cyclic

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

/-- The differences used by the generic family: `5+2i`, `3j+3-i`, `3j+8+i` for `i < j`. -/
def shiftedCycleDiffs (j : ℕ) : Finset ℕ :=
  ((Finset.range j).image fun i => 5 + 2*i) ∪ ((Finset.range j).image fun i => 3*j + 3 - i) ∪
    ((Finset.range j).image fun i => 3*j + 8 + i)

theorem mem_shiftedCycleDiffs {j d : ℕ} : d ∈ shiftedCycleDiffs j ↔
    (5 ≤ d ∧ d ≤ 2*j + 3 ∧ d % 2 = 1) ∨ (2*j + 4 ≤ d ∧ d ≤ 3*j + 3) ∨
      (3*j + 8 ≤ d ∧ d ≤ 4*j + 7) := by
  simp only [shiftedCycleDiffs, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) <;> omega
  · rintro (h | h | h)
    · exact Or.inl (Or.inl ⟨(d - 5)/2, by omega, by omega⟩)
    · exact Or.inl (Or.inr ⟨3*j + 3 - d, by omega, by omega⟩)
    · exact Or.inr ⟨d - (3*j + 8), by omega, by omega⟩

/-- Sums over the generic differences, read off triple by triple. -/
theorem sum_shiftedCycleDiffs {M : Type*} [AddCommMonoid M] (j : ℕ) (f : ℕ → M) :
    ∑ d ∈ shiftedCycleDiffs j, f d =
      ∑ i ∈ Finset.range j, (f (5 + 2*i) + f (3*j + 3 - i) + f (3*j + 8 + i)) := by
  have d1 : Disjoint ((Finset.range j).image fun i => 5 + 2*i)
      ((Finset.range j).image fun i => 3*j + 3 - i) := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [Finset.mem_image, Finset.mem_range] at h1 h2
    obtain ⟨i, hi, rfl⟩ := h1
    obtain ⟨i', hi', h⟩ := h2
    omega
  have d2 : Disjoint (((Finset.range j).image fun i => 5 + 2*i) ∪
      ((Finset.range j).image fun i => 3*j + 3 - i))
      ((Finset.range j).image fun i => 3*j + 8 + i) := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at h1 h2
    obtain ⟨i', hi', rfl⟩ := h2
    rcases h1 with ⟨i, hi, h⟩ | ⟨i, hi, h⟩ <;> omega
  have i1 : Set.InjOn (fun i : ℕ => 5 + 2*i) (Finset.range j) := fun a _ b _ h => by
    have h' : 5 + 2*a = 5 + 2*b := h
    omega
  have i2 : Set.InjOn (fun i : ℕ => 3*j + 3 - i) (Finset.range j) := fun a ha b hb h => by
    have h' : 3*j + 3 - a = 3*j + 3 - b := h
    have := Finset.mem_range.mp (Finset.mem_coe.mp ha)
    have := Finset.mem_range.mp (Finset.mem_coe.mp hb)
    omega
  have i3 : Set.InjOn (fun i : ℕ => 3*j + 8 + i) (Finset.range j) := fun a _ b _ h => by
    have h' : 3*j + 8 + a = 3*j + 8 + b := h
    omega
  rw [shiftedCycleDiffs, Finset.sum_union d2, Finset.sum_union d1, Finset.sum_image i1,
    Finset.sum_image i2, Finset.sum_image i3, Finset.sum_add_distrib, Finset.sum_add_distrib]

theorem card_shiftedCycleDiffs (j : ℕ) : (shiftedCycleDiffs j).card = 3*j := by
  rw [Finset.card_eq_sum_ones, sum_shiftedCycleDiffs]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  omega

theorem shiftedCycleDiffs_subset {n j : ℕ} (hj : 4*j + 7 ≤ (n-1)/2) :
    shiftedCycleDiffs j ⊆ Finset.Icc 1 ((n-1)/2) := by
  intro d hd
  rw [mem_shiftedCycleDiffs] at hd
  rw [Finset.mem_Icc]
  omega

variable {n : ℕ} [NeZero n]

/-- The generic family: `j` disjoint developments of `0, 5+2i, 3j+8+i`. -/
def shiftedCycleBlocks (n j : ℕ) [NeZero n] : Blocks (ZMod n) :=
  ∑ i ∈ Finset.range j, devTriple ((5 + 2*i : ℕ) : ZMod n) ((3*j + 3 - i : ℕ) : ZMod n)

private theorem shiftedCycle_facts {j i : ℕ} (hj : 4*j + 7 < n) (hi : i < j) :
    ((5 + 2*i : ℕ) : ZMod n) ≠ 0 ∧ ((3*j + 3 - i : ℕ) : ZMod n) ≠ 0 ∧
      ((5 + 2*i : ℕ) : ZMod n) + ((3*j + 3 - i : ℕ) : ZMod n) = ((3*j + 8 + i : ℕ) : ZMod n) ∧
      ((3*j + 8 + i : ℕ) : ZMod n) ≠ 0 := by
  refine ⟨zmod_natCast_ne_zero (by omega) (by omega), zmod_natCast_ne_zero (by omega) (by omega),
    ?_, zmod_natCast_ne_zero (by omega) (by omega)⟩
  rw [← Nat.cast_add]
  exact congrArg _ (by omega)

theorem isTripleSystem_shiftedCycleBlocks {j : ℕ} (hj : 4*j + 7 < n) :
    IsTripleSystem (shiftedCycleBlocks n j) := by
  apply isTripleSystem_finsetSum
  intro i hi
  obtain ⟨ha, hb, hab, hc⟩ := shiftedCycle_facts (n := n) hj (Finset.mem_range.mp hi)
  exact isTripleSystem_devTriple ha hb (hab ▸ hc)

/-- The generic family covers each class in `shiftedCycleDiffs j` exactly once. -/
theorem pairMultiplicity_shiftedCycleBlocks {j : ℕ} (hj : 4*j + 7 < n) {x y : ZMod n} (hxy : x ≠ y) :
    pairMultiplicity (shiftedCycleBlocks n j) x y = ∑ d ∈ shiftedCycleDiffs j, diffCount (d : ZMod n) x y := by
  rw [shiftedCycleBlocks, pairMultiplicity_finsetSum, sum_shiftedCycleDiffs]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨ha, hb, hab, hc⟩ := shiftedCycle_facts (n := n) hj (Finset.mem_range.mp hi)
  rw [pairMultiplicity_devTriple ha hb (hab ▸ hc) hxy, hab]

def cycleClasses : Finset ℕ := {1,2,3,6}

/-- Old packing leaving all four reserved cycle differences free. -/
theorem exists_cyclePacking {n j : ℕ} [NeZero n] (hn : 4*j+7 ≤ (n-1)/2) :
    ∃ (G : Finset ℕ) (T : Blocks (ZMod n)),
      G ⊆ Finset.Icc 1 ((n-1)/2) ∧ G.card = 3*j ∧ Disjoint G cycleClasses ∧
      IsTripleSystem T ∧ ∀ {x y : ZMod n}, x ≠ y →
        pairMultiplicity T x y = ∑ d ∈ G, diffCount (d : ZMod n) x y := by
  by_cases hj : j = 1
  · subst j
    have h4 : (4 : ZMod n) ≠ 0 := zmod_natCast_ne_zero (d := 4) (by decide) (by omega)
    have h5 : (5 : ZMod n) ≠ 0 := zmod_natCast_ne_zero (d := 5) (by decide) (by omega)
    have h9 : (9 : ZMod n) ≠ 0 := zmod_natCast_ne_zero (d := 9) (by decide) (by omega)
    have he : (4 : ZMod n) + 5 = 9 := by ring
    refine ⟨{4,5,9}, devTriple 4 5, ?_, by decide, by decide, isTripleSystem_devTriple h4 h5 (he ▸ h9), ?_⟩
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro x y hxy
      rw [pairMultiplicity_devTriple h4 h5 (he ▸ h9) hxy, he,
        Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5,9} : Finset ℕ)),
        Finset.sum_insert (by decide : (5 : ℕ) ∉ ({9} : Finset ℕ)), Finset.sum_singleton]
      norm_num
      rw [add_assoc]
  · refine ⟨shiftedCycleDiffs j, shiftedCycleBlocks n j, shiftedCycleDiffs_subset hn,
      card_shiftedCycleDiffs j, ?_, isTripleSystem_shiftedCycleBlocks (by omega), ?_⟩
    · rw [Finset.disjoint_left]
      intro d hG hC
      rw [mem_shiftedCycleDiffs] at hG
      simp only [cycleClasses, Finset.mem_insert, Finset.mem_singleton] at hC
      omega
    · exact fun hxy => pairMultiplicity_shiftedCycleBlocks (by omega) hxy

#print axioms exists_cyclePacking

end SarvateZhang
