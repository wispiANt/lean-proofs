module

public import Joined.GaussianShift
public import Joined.SectionFiber
public import Joined.SectionTypeMixture

@[expose] public section

/-! Finite uniform disintegration by the end type. -/

open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

namespace Diffuse

theorem section_uniform_sumEquiv_product {X Y T : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [DecidableEq T]
    [MeasurableSpace (Finset (X ⊕ Y))] [DiscreteMeasurableSpace (Finset (X ⊕ Y))]
    [MeasurableSpace (Finset X)] [DiscreteMeasurableSpace (Finset X)]
    [MeasurableSpace (Finset Y)] [DiscreteMeasurableSpace (Finset Y)]
    (type : Finset X → T) (τ : T) (d j : ℕ) (hj : j ≤ d)
    (hType : ∀ U, type U = τ → U.card = j)
    (hNonempty : (sectionTypedSlice (Y := Y) type τ d).Nonempty) :
    let A := sectionTypedSlice (Y := Y) type τ d
    let E := sectionEndTypeFiber type τ j
    let B := ((univ : Finset Y).powersetCard (d-j))
    (Measure.uniformOfFinset A).map (Finset.sumEquiv : Finset (X ⊕ Y) → Finset X × Finset Y) =
      (Measure.uniformOfFinset E).prod (Measure.uniformOfFinset B) := by
  classical
  intro A E B
  have he : A.map Finset.sumEquiv.toEquiv.toEmbedding = E.product B :=
    section_type_fiber_product type τ d j hj hType
  have hcard : A.card = E.card*B.card := by
    rw [← card_map Finset.sumEquiv.toEquiv.toEmbedding,he]
    exact Finset.card_product E B
  have hm : Measurable (Finset.sumEquiv : Finset (X ⊕ Y) → Finset X × Finset Y) :=
    Measurable.of_discrete
  apply Measure.ext_of_singleton
  intro z
  obtain ⟨u,v⟩ := z
  have hz : ({(u,v)} : Set (Finset X × Finset Y)) = ({u} : Set (Finset X)) ×ˢ ({v} : Set (Finset Y)) := by
    ext x
    simp [Prod.ext_iff]
  rw [Measure.map_apply hm (measurableSet_singleton _),hz,
    Measure.prod_prod,Measure.uniformOfFinset_apply,Measure.uniformOfFinset_apply_singleton,
    Measure.uniformOfFinset_apply_singleton,hcard]
  have hF : (A.filter (fun x => Finset.sumEquiv x ∈ ({u} : Set (Finset X)) ×ˢ ({v} : Set (Finset Y)))).card =
      if u ∈ E ∧ v ∈ B then 1 else 0 := by
    rw [← card_map Finset.sumEquiv.toEquiv.toEmbedding]
    have hmap : (A.filter (fun x => Finset.sumEquiv x ∈ ({u} : Set (Finset X)) ×ˢ
        ({v} : Set (Finset Y)))).map Finset.sumEquiv.toEquiv.toEmbedding =
        (E.product B).filter (· = (u,v)) := by
      rw [← he]
      ext z
      constructor
      · intro h
        obtain ⟨x,hx,rfl⟩ := mem_map.mp h
        refine mem_filter.mpr ⟨mem_map.mpr ⟨x,(mem_filter.mp hx).1,rfl⟩,?_⟩
        change Finset.sumEquiv x = (u,v)
        exact Prod.ext ((mem_filter.mp hx).2.1) ((mem_filter.mp hx).2.2)
      · intro h
        obtain ⟨x,hx,rfl⟩ := mem_map.mp (mem_filter.mp h).1
        refine mem_map.mpr ⟨x,mem_filter.mpr ⟨hx,?_⟩,rfl⟩
        change Finset.sumEquiv x ∈ ({u} : Set (Finset X)) ×ˢ ({v} : Set (Finset Y))
        have he : Finset.sumEquiv x = (u,v) := (mem_filter.mp h).2
        rw [he]
        simp
    rw [hmap]
    by_cases h : u ∈ E ∧ v ∈ B
    · have hf : (E.product B).filter (· = (u,v)) = {(u,v)} := by
        ext z
        by_cases hz : z = (u,v) <;> simp [hz,h.1,h.2]
      rw [hf,if_pos h,Finset.card_singleton]
    · have hf : (E.product B).filter (· = (u,v)) = ∅ := by
        ext z
        by_cases hz : z = (u,v) <;> simp [hz,h]
      rw [hf,if_neg h,Finset.card_empty]
  have hz' : (A.filter (· ∈ (Finset.sumEquiv : Finset (X ⊕ Y) → _) ⁻¹' ({u} : Set (Finset X)) ×ˢ
      ({v} : Set (Finset Y)))) = (A.filter fun x => Finset.sumEquiv x ∈ ({u} : Set (Finset X)) ×ˢ
      ({v} : Set (Finset Y))) := by ext x; simp only [mem_filter,Set.mem_preimage]
  rw [hz']
  rw [hF]
  by_cases hu : u ∈ E <;> by_cases hv : v ∈ B <;> simp [hu,hv]
  rw [ENNReal.mul_inv (Or.inr (by finiteness)) (Or.inl (by finiteness))]

theorem section_uniform_partition {X T : Type*} [Fintype X] [Fintype T] [DecidableEq T] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (A : Finset X) (t : X → T) :
    Measure.uniformOfFinset A =
      ∑ τ : T, ((A.filter fun x => t x = τ).card / (A.card : ℝ≥0∞)) •
        Measure.uniformOfFinset (A.filter fun x => t x = τ) := by
  classical
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.uniformOfFinset_apply_singleton]
  simp only [FunLike.coe_sum,Finset.sum_apply]
  simp only [smul_apply,smul_eq_mul,Measure.uniformOfFinset_apply_singleton]
  by_cases hx : x ∈ A
  · rw [if_pos hx,Finset.sum_eq_single (t x)]
    · let B := A.filter fun z => t z = t x
      have hb : x ∈ B := mem_filter.mpr ⟨hx,rfl⟩
      rw [if_pos hb]
      have hB : (B.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨x,hb⟩).ne'
      change _ = (B.card:ℝ≥0∞)/(A.card:ℝ≥0∞) * (B.card:ℝ≥0∞)⁻¹
      rw [div_eq_mul_inv,mul_right_comm,ENNReal.mul_inv_cancel hB (by finiteness),one_mul]
    · intro τ _ hτ
      simp [Ne.symm hτ]
    · simp
  · simp [hx]

end Diffuse
