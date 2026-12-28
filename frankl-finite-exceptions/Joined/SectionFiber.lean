module

public import Mathlib.Data.Finset.Sum
public import Mathlib.Probability.Distributions.Uniform
public import Joined.BridgeSliceMass

@[expose] public section

/-! A finite uniform slice conditioned on an end type has an exactly
uniform middle row. -/

open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace Diffuse

def sectionEndTypeFiber {X T : Type*} [Fintype X] [DecidableEq X] [DecidableEq T]
    (type : Finset X → T) (τ : T) (j : ℕ) : Finset (Finset X) :=
  (univ.powersetCard j).filter fun U => type U = τ

def sectionTypedSlice {X Y T : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [DecidableEq T] (type : Finset X → T) (τ : T) (d : ℕ) : Finset (Finset (X ⊕ Y)) :=
  (univ.powersetCard d).filter fun U => type U.toLeft = τ

theorem section_type_fiber_product {X Y T : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [DecidableEq T] (type : Finset X → T) (τ : T) (d j : ℕ) (hj : j ≤ d)
    (hType : ∀ U, type U = τ → U.card = j) :
    (sectionTypedSlice (Y := Y) type τ d).map Finset.sumEquiv.toEquiv.toEmbedding =
      (sectionEndTypeFiber type τ j).product (univ.powersetCard (d-j)) := by
  ext p
  obtain ⟨u,v⟩ := p
  constructor
  · intro hp
    obtain ⟨w,hw,hp⟩ := mem_map.mp hp
    have ht : type w.toLeft = τ := (mem_filter.mp hw).2
    have hcard := (mem_powersetCard.mp (mem_filter.mp hw).1).2
    have hleft := hType w.toLeft ht
    have hright : w.toRight.card = d-j := by
      rw [← hcard,← card_toLeft_add_card_toRight,hleft,Nat.add_sub_cancel_left]
    change (w.toLeft,w.toRight) = (u,v) at hp
    rw [← hp]
    exact mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hleft⟩,ht⟩,
        mem_powersetCard.mpr ⟨subset_univ _,hright⟩⟩
  · intro hp
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    refine mem_map.mpr ⟨u.disjSum v,?_ ,Finset.sumEquiv.right_inv (u,v)⟩
    suffices (u.disjSum v).card = d by
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,this⟩,
        by simpa using (mem_filter.mp hu).2⟩
    rw [card_disjSum,(mem_powersetCard.mp (mem_filter.mp hu).1).2,(mem_powersetCard.mp hv).2]
    omega

theorem section_type_fiber_uniform {X Y T : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [DecidableEq T] [MeasurableSpace (Finset (X ⊕ Y))] [DiscreteMeasurableSpace (Finset (X ⊕ Y))]
    [MeasurableSpace (Finset Y)] [DiscreteMeasurableSpace (Finset Y)]
    (type : Finset X → T) (τ : T) (d j : ℕ) (hj : j ≤ d)
    (hType : ∀ U, type U = τ → U.card = j)
    (hNonempty : (sectionTypedSlice (Y := Y) type τ d).Nonempty) :
    let A := sectionTypedSlice (Y := Y) type τ d
    let B := ((univ : Finset Y).powersetCard (d-j))
    (Measure.uniformOfFinset A).map Finset.toRight = Measure.uniformOfFinset B := by
  classical
  intro A B
  let E := sectionEndTypeFiber type τ j
  have he : A.map Finset.sumEquiv.toEquiv.toEmbedding = E.product B :=
    section_type_fiber_product type τ d j hj hType
  have hEB : (E.product B).Nonempty := he ▸ hNonempty.map
  obtain ⟨p,hp⟩ := hEB
  have hE : E.Nonempty := ⟨p.1,(mem_product.mp hp).1⟩
  have hcard : A.card = E.card*B.card := by
    rw [← card_map Finset.sumEquiv.toEquiv.toEmbedding,he]
    exact Finset.card_product E B
  have hm : Measurable (Finset.toRight : Finset (X ⊕ Y) → Finset Y) := Measurable.of_discrete
  apply Measure.ext_of_singleton
  intro v
  rw [Measure.map_apply hm (measurableSet_singleton v),Measure.uniformOfFinset_apply,
    Measure.uniformOfFinset_apply_singleton]
  have hset : (A.filter (· ∈ Finset.toRight ⁻¹' ({v} : Set (Finset Y)))) =
      A.filter (fun U => U.toRight = v) := by ext U; simp
  rw [hset]
  have hFin : (A.filter fun U => U.toRight = v).map Finset.sumEquiv.toEquiv.toEmbedding =
      E.product (B.filter (· = v)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hp
      have hw' : Finset.sumEquiv w ∈ E.product B :=
        he ▸ mem_map.mpr ⟨w,(mem_filter.mp hw).1,rfl⟩
      exact mem_product.mpr ⟨(mem_product.mp hw').1,
        mem_filter.mpr ⟨(mem_product.mp hw').2,(mem_filter.mp hw).2⟩⟩
    · intro hp
      obtain ⟨hu,hv⟩ := mem_product.mp hp
      have hh : p ∈ A.map Finset.sumEquiv.toEquiv.toEmbedding := by
        rw [he]
        exact mem_product.mpr ⟨hu,(mem_filter.mp hv).1⟩
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hh
      exact mem_map.mpr ⟨w,mem_filter.mpr ⟨hw,(mem_filter.mp hv).2⟩,rfl⟩
  have hCount : (A.filter fun U => U.toRight = v).card = E.card*(B.filter (· = v)).card := by
    rw [← card_map Finset.sumEquiv.toEquiv.toEmbedding,hFin]
    exact Finset.card_product _ _
  rw [hCount,hcard]
  by_cases hv : v ∈ B
  · have hOne : B.filter (· = v) = {v} := by ext x; by_cases h : x = v <;> simp [h,hv]
    have hz : (E.card:ℝ≥0∞) ≠ 0 := by exact_mod_cast hE.card_pos.ne'
    rw [if_pos hv,hOne,Finset.card_singleton,Nat.mul_one,Nat.cast_mul,div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl hz) (Or.inl (by finiteness))]
    rw [← mul_assoc,ENNReal.mul_inv_cancel hz (by finiteness),one_mul]
  · have hEmpty : B.filter (· = v) = ∅ := by ext x; by_cases h : x = v <;> simp [h,hv]
    simp [hv,hEmpty]

end Diffuse
