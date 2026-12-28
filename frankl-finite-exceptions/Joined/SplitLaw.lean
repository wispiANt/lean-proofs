module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Uniform

@[expose] public section

/-! Exact finite law of the uniform slice under a binary split (§3.2). -/

open Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory

namespace Diffuse

variable {α : Type*} [DecidableEq α]

private theorem splitFiber_bijection (L R : Finset α) (hLR : Disjoint L R)
    (h y : ℕ) (hy : y ≤ h) :
    let S := (L.powersetCard y).product (R.powersetCard (h - y))
    let T := ((L ∪ R).powersetCard h).filter fun X => (X ∩ L).card = y
    (∀ z ∈ S, z.1 ∪ z.2 ∈ T) ∧ (∀ X ∈ T, (X ∩ L, X ∩ R) ∈ S) ∧
      (∀ z ∈ S, ((z.1 ∪ z.2) ∩ L, (z.1 ∪ z.2) ∩ R) = z) ∧
      (∀ X ∈ T, (X ∩ L) ∪ (X ∩ R) = X) := by
  intro S T
  have hsplit (X : Finset α) (hx : X ⊆ L ∪ R) :
      (X ∩ L) ∪ (X ∩ R) = X := by
    rw [← inter_union_distrib_left, inter_eq_left.mpr hx]
  have hpiece (A B : Finset α) (hA : A ⊆ L) (hB : B ⊆ R) :
      (A ∪ B) ∩ L = A ∧ (A ∪ B) ∩ R = B := by
    rw [union_inter_distrib_right, union_inter_distrib_right, inter_eq_left.mpr hA,
      inter_eq_left.mpr hB, disjoint_iff_inter_eq_empty.mp (hLR.symm.mono_left hB),
      disjoint_iff_inter_eq_empty.mp (hLR.mono_left hA), union_empty, empty_union]
    exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨⟨hl, hyl⟩, ⟨hr, hyr⟩⟩ := (mem_product.mp hz).imp
      mem_powersetCard.mp mem_powersetCard.mp
    have hd := hLR.mono hl hr
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset_union hl hr,
      by rw [card_union_of_disjoint hd, hyl, hyr, Nat.add_sub_of_le hy]⟩,
      by rw [(hpiece _ _ hl hr).1, hyl]⟩
  · intro X hX
    obtain ⟨hxs, hXl⟩ := mem_filter.mp hX
    obtain ⟨hsub, hXh⟩ := mem_powersetCard.mp hxs
    have hd : Disjoint (X ∩ L) (X ∩ R) := hLR.mono inter_subset_right inter_subset_right
    have hs := card_union_of_disjoint hd
    rw [hsplit X hsub, hXh, hXl] at hs
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hXl⟩,
      mem_powersetCard.mpr ⟨inter_subset_right, by change (X ∩ R).card = h - y; omega⟩⟩
  · intro z hz
    obtain ⟨hl, hr⟩ := (mem_product.mp hz).imp
      (fun h => (mem_powersetCard.mp h).1) (fun h => (mem_powersetCard.mp h).1)
    exact Prod.ext (hpiece _ _ hl hr).1 (hpiece _ _ hl hr).2
  · intro X hX
    exact hsplit X (mem_powersetCard.mp (mem_filter.mp hX).1).1

/-- The cardinality of the split fiber is the product of the child slice sizes. -/
theorem split_fiber_card (L R : Finset α) (hLR : Disjoint L R)
    (h y : ℕ) (hy : y ≤ h) :
    (((L ∪ R).powersetCard h).filter fun X => (X ∩ L).card = y).card =
      L.card.choose y * R.card.choose (h - y) := by
  obtain ⟨hst, hts, hl, hr⟩ := splitFiber_bijection L R hLR h y hy
  have hc := Finset.card_nbij' (fun z : Finset α × Finset α => z.1 ∪ z.2)
    (fun X => (X ∩ L, X ∩ R)) hst hts hl hr
  simpa using hc.symm

private theorem map_uniform_finite_bij {A B : Type*} [DecidableEq A] [DecidableEq B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A]
    [MeasurableSingletonClass B] (S : Finset A) (T : Finset B)
    (f : A → B) (g : B → A) (hf : Measurable f)
    (hfst : ∀ x ∈ S, f x ∈ T) (hsnd : ∀ y ∈ T, g y ∈ S)
    (hgf : ∀ x ∈ S, g (f x) = x) (hfg : ∀ y ∈ T, f (g y) = y) :
    (uniformOfFinset S).map f = uniformOfFinset T := by
  classical
  ext E hE
  rw [Measure.map_apply hf hE, uniformOfFinset_apply, uniformOfFinset_apply,
    Finset.card_nbij' f g hfst hsnd hgf hfg]
  congr 2
  apply Finset.card_nbij' f g
  · intro x hx
    obtain ⟨hxS, hxE⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hfst x hxS, hxE⟩
  · intro y hy
    obtain ⟨hyT, hyE⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hsnd y hyT, by simpa [hfg y hyT] using hyE⟩
  · exact fun x hx => hgf x (mem_filter.mp hx).1
  · exact fun y hy => hfg y (mem_filter.mp hy).1

private theorem uniform_product {A B : Type*} [Countable A] [Countable B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A]
    [MeasurableSingletonClass B] (S : Finset A) (T : Finset B) :
    uniformOfFinset (S.product T) = (uniformOfFinset S).prod (uniformOfFinset T) := by
  classical
  apply Measure.ext_of_singleton
  rintro ⟨x,y⟩
  have he : ({(x, y)} : Set (A × B)) = ({x} : Set A) ×ˢ ({y} : Set B) := by
    ext z
    simp [Prod.ext_iff]
  conv_rhs => rw [he, Measure.prod_prod]
  rw [uniformOfFinset_apply_singleton, uniformOfFinset_apply_singleton,
    uniformOfFinset_apply_singleton]
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ T <;>
    simp [Finset.mem_product, Finset.card_product, Nat.cast_mul, ENNReal.mul_inv, hx, hy]

/-- Given the left count, the two child subsets have the product of their
uniform slice laws. The probability of the conditioning event is given by
`split_fiber_card` divided by the parent slice size. -/
theorem split_fiber_uniform_product [Fintype α] [MeasurableSpace (Finset α)]
    [DiscreteMeasurableSpace (Finset α)]
    (L R : Finset α) (hLR : Disjoint L R) (h y : ℕ) (hy : y ≤ h) :
    (uniformOfFinset (((L ∪ R).powersetCard h).filter fun X => (X ∩ L).card = y)).map
      (fun X => (X ∩ L, X ∩ R)) =
      (uniformOfFinset (L.powersetCard y)).prod (uniformOfFinset (R.powersetCard (h - y))) := by
  rw [← uniform_product]
  obtain ⟨hst, hts, hl, hr⟩ := splitFiber_bijection L R hLR h y hy
  exact map_uniform_finite_bij _ _ _ _ Measurable.of_discrete hts hst hr hl

end Diffuse
