module

public import Mathlib.Tactic
public import Joined.LastTools.Moments
public import Joined.OverlapDerivative
public import Joined.OverlapOrbits

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

/-- Labels selected by a bit field. -/
def bitFieldSupport {m : ℕ} (x : Fin m → Bool) : Finset (Fin m) :=
  univ.filter (fun i => x i = true)

/-- Uniform thinning weight with value zero in the shortage case. -/
noncomputable def bitThinWeight {m : ℕ} (k : ℕ) (x : Fin m → Bool) (X : Finset (Fin m)) : ℝ :=
  if X ⊆ bitFieldSupport x ∧ X.card = k
  then 1 / ((bitFieldSupport x).card.choose k : ℝ) else 0

/-- When there is no shortage, uniform thinning retains a prescribed
selected label with probability equal to the target rank divided by the
number of available labels. -/
theorem bit_thinning_selected_weight {m k : ℕ} (x : Fin m → Bool)
    (hk : k ≤ (bitFieldSupport x).card) {i : Fin m} (hi : i ∈ bitFieldSupport x) :
    (∑ X ∈ (univ : Finset (Fin m)).powersetCard k,
      if i ∈ X then bitThinWeight k x X else 0) = (k : ℝ) / (bitFieldSupport x).card := by
  classical
  let U := bitFieldSupport x
  let S := (univ : Finset (Fin m)).powersetCard k
  have hfilter : S.filter (· ⊆ U) = U.powersetCard k := by
    ext X
    simp [S, and_comm]
  rw [← LastTools.smean_mem hk hi, LastTools.smean_eq, ← hfilter, sum_filter, sum_div]
  refine sum_congr rfl fun X hX => ?_
  have hcard := (mem_powersetCard.mp hX).2
  by_cases hXi : i ∈ X <;> by_cases hXU : X ⊆ U <;> simp [bitThinWeight,U,hcard,hXi,hXU]

/-- With exactly one double label and enough labels in each field, the
thinned pair has one overlap precisely when both rows retain the label. -/
theorem bit_thinning_one_overlap_given_double {m k l : ℕ}
    (x y : Fin m → Bool) {i : Fin m}
    (hk : k ≤ (bitFieldSupport x).card) (hl : l ≤ (bitFieldSupport y).card)
    (hxy : bitFieldSupport x ∩ bitFieldSupport y = {i}) :
    (∑ z ∈ overlapOrbit m k l 1, bitThinWeight k x z.1 * bitThinWeight l y z.2) =
      ((k : ℝ) / (bitFieldSupport x).card) * ((l : ℝ) / (bitFieldSupport y).card) := by
  classical
  have hi : i ∈ bitFieldSupport x ∩ bitFieldSupport y := by simp [hxy]
  rw [← bit_thinning_selected_weight x hk (mem_inter.mp hi).1,
    ← bit_thinning_selected_weight y hl (mem_inter.mp hi).2]
  unfold overlapOrbit
  rw [sum_filter, sum_mul_sum]
  change (∑ z ∈ ((univ : Finset (Fin m)).powersetCard k) ×ˢ
      ((univ : Finset (Fin m)).powersetCard l),
    if #(z.1 ∩ z.2) = 1 then bitThinWeight k x z.1 * bitThinWeight l y z.2 else 0) = _
  rw [Finset.sum_product]
  refine sum_congr rfl fun X hX => sum_congr rfl fun Y hY => ?_
  by_cases hXU : X ⊆ bitFieldSupport x
  · by_cases hYV : Y ⊆ bitFieldSupport y
    · have hsub : X ∩ Y ⊆ {i} := hxy ▸ inter_subset_inter hXU hYV
      have he : #(X ∩ Y) = 1 ↔ i ∈ X ∧ i ∈ Y := by
        constructor
        · intro hc
          have hset : X ∩ Y = {i} := eq_of_subset_of_card_le hsub (by simp [hc])
          exact mem_inter.mp (by simp [hset])
        · intro hand
          have hset : X ∩ Y = {i} := Subset.antisymm hsub (singleton_subset_iff.mpr
            (mem_inter.mpr hand))
          simp [hset]
      by_cases hiX : i ∈ X <;> by_cases hiY : i ∈ Y <;> simp [he,hiX,hiY]
    · have hzero : bitThinWeight l y Y = 0 := by simp [bitThinWeight,hYV]
      simp [hzero]
  · have hzero : bitThinWeight k x X = 0 := by simp [bitThinWeight,hXU]
    simp [hzero]

def bitPerm {m : ℕ} (e : Equiv.Perm (Fin m)) : Equiv.Perm (Fin m → Bool) :=
  Equiv.arrowCongr e (Equiv.refl Bool)

@[simp] theorem bitPerm_apply {m : ℕ} (e : Equiv.Perm (Fin m))
    (x : Fin m → Bool) (i : Fin m) :
    bitPerm e x (e i) = x i := by simp [bitPerm, Equiv.arrowCongr]

theorem support_bitPerm {m : ℕ} (e : Equiv.Perm (Fin m)) (x : Fin m → Bool) :
    bitFieldSupport (bitPerm e x) = (bitFieldSupport x).map e.toEmbedding := by
  ext i
  obtain ⟨j,rfl⟩ := e.surjective i
  change e j ∈ univ.filter (fun i => bitPerm e x i = true) ↔ _
  rw [mem_filter, mem_map]
  simp only [mem_univ, true_and, bitPerm_apply]
  constructor
  · intro hj
    exact ⟨j, by simp [bitFieldSupport,hj], rfl⟩
  · rintro ⟨k,hk,h⟩
    have he : k = j := e.injective h
    simpa [bitFieldSupport,he] using hk

theorem bitThinWeight_map {m : ℕ} (k : ℕ) (e : Equiv.Perm (Fin m))
    (x : Fin m → Bool) (X : Finset (Fin m)) :
    bitThinWeight k (bitPerm e x) (X.map e.toEmbedding) = bitThinWeight k x X := by
  simp [bitThinWeight,support_bitPerm]

private theorem bitFieldWeight_map {m : ℕ} (e : Equiv.Perm (Fin m))
    (a b t : ℝ) (x y : Fin m → Bool) :
    (∏ i, jointBitWeight a b t (bitPerm e x i) (bitPerm e y i)) =
      ∏ i, jointBitWeight a b t (x i) (y i) := by
  rw [← Equiv.prod_comp e (fun i => jointBitWeight a b t (bitPerm e x i) (bitPerm e y i))]
  simp

private theorem bitFieldSlope_map {m : ℕ} (e : Equiv.Perm (Fin m))
    (a b : ℝ) (x y : Fin m → Bool) :
    bitFieldSlope a b (bitPerm e x) (bitPerm e y) = bitFieldSlope a b x y := by
  have h := hasDerivAt_bit_field a b (bitPerm e x) (bitPerm e y)
  simp_rw [bitFieldWeight_map e a b] at h
  exact h.unique (hasDerivAt_bit_field a b x y)

/-- Weight on two output rows after independent uniform thinnings. -/
noncomputable def bitThinningLaw {m : ℕ} (a b t : ℝ) (k l : ℕ)
    (z : Finset (Fin m) × Finset (Fin m)) : ℝ :=
  ∑ x : Fin m → Bool, ∑ y : Fin m → Bool,
    (∏ i, jointBitWeight a b t (x i) (y i)) *
      (bitThinWeight k x z.1 * bitThinWeight l y z.2)

/-- The signed weight on the two output slices obtained by differentiating
the independent thinnings of the two bit fields. -/
noncomputable def bitThinningSlope {m : ℕ} (a b : ℝ) (k l : ℕ)
    (z : Finset (Fin m) × Finset (Fin m)) : ℝ :=
  ∑ x : Fin m → Bool, ∑ y : Fin m → Bool,
    bitFieldSlope a b x y * (bitThinWeight k x z.1 * bitThinWeight l y z.2)

theorem hasDerivAt_bit_thinning_law {m : ℕ} (a b : ℝ) (k l : ℕ)
    (z : Finset (Fin m) × Finset (Fin m)) :
    HasDerivAt (fun t => bitThinningLaw a b t k l z) (bitThinningSlope a b k l z) 0 :=
  hasDerivAt_bit_field_average a b (fun x y => bitThinWeight k x z.1 * bitThinWeight l y z.2)

theorem bit_thinning_law_invariant {m : ℕ} (a b t : ℝ) (k l : ℕ)
    (e : Equiv.Perm (Fin m)) (X Y : Finset (Fin m)) :
    bitThinningLaw a b t k l (X.map e.toEmbedding,Y.map e.toEmbedding) =
      bitThinningLaw a b t k l (X,Y) := by
  dsimp only [bitThinningLaw]
  rw [← Equiv.sum_comp (bitPerm e) (fun x => ∑ y : Fin m → Bool,
    (∏ i, jointBitWeight a b t (x i) (y i)) * (bitThinWeight k x (X.map e.toEmbedding) *
      bitThinWeight l y (Y.map e.toEmbedding)))]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (bitPerm e) (fun y => (∏ i, jointBitWeight a b t (bitPerm e x i) (y i)) *
    (bitThinWeight k (bitPerm e x) (X.map e.toEmbedding) * bitThinWeight l y (Y.map e.toEmbedding)))]
  simp only [bitFieldWeight_map,bitThinWeight_map]

theorem bit_thinning_slope_invariant {m : ℕ} (a b : ℝ) (k l : ℕ)
    (e : Equiv.Perm (Fin m)) (X Y : Finset (Fin m)) :
    bitThinningSlope a b k l (X.map e.toEmbedding,Y.map e.toEmbedding) =
      bitThinningSlope a b k l (X,Y) := by
  dsimp only [bitThinningSlope]
  rw [← Equiv.sum_comp (bitPerm e) (fun x => ∑ y : Fin m → Bool,
    bitFieldSlope a b x y * (bitThinWeight k x (X.map e.toEmbedding) *
      bitThinWeight l y (Y.map e.toEmbedding)))]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (bitPerm e) (fun y => bitFieldSlope a b (bitPerm e x) y *
    (bitThinWeight k (bitPerm e x) (X.map e.toEmbedding) * bitThinWeight l y (Y.map e.toEmbedding)))]
  simp only [bitFieldSlope_map,bitThinWeight_map]

theorem bit_thinning_slope_support {m : ℕ} (a b : ℝ) (k l : ℕ)
    (z : Finset (Fin m) × Finset (Fin m)) (hz : 2 ≤ #(z.1 ∩ z.2)) :
    bitThinningSlope a b k l z = 0 := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hz
  unfold bitThinningSlope
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  by_cases hX : z.1 ⊆ bitFieldSupport x ∧ z.1.card = k
  · by_cases hY : z.2 ⊆ bitFieldSupport y ∧ z.2.card = l
    · have hxi := (mem_filter.mp (hX.1 (mem_inter.mp hi).1)).2
      have hyi := (mem_filter.mp (hY.1 (mem_inter.mp hi).2)).2
      have hxj := (mem_filter.mp (hX.1 (mem_inter.mp hj).1)).2
      have hyj := (mem_filter.mp (hY.1 (mem_inter.mp hj).2)).2
      rw [bit_field_slope_two_doubles a b x y hij hxi hyi hxj hyj, zero_mul]
    · simp [bitThinWeight,hY]
  · simp [bitThinWeight,hX]

/-- Under the zero-double law, no two thinned rows can meet. -/
theorem bit_thinning_zero_disjoint {m : ℕ} (a b : ℝ) (k l : ℕ)
    (z : Finset (Fin m) × Finset (Fin m)) (hz : 0 < #(z.1 ∩ z.2)) :
    bitThinningLaw a b 0 k l z = 0 := by
  obtain ⟨i, hi⟩ := card_pos.mp hz
  unfold bitThinningLaw
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  by_cases hX : z.1 ⊆ bitFieldSupport x ∧ z.1.card = k
  · by_cases hY : z.2 ⊆ bitFieldSupport y ∧ z.2.card = l
    · have hxi := (mem_filter.mp (hX.1 (mem_inter.mp hi).1)).2
      have hyi := (mem_filter.mp (hY.1 (mem_inter.mp hi).2)).2
      rw [prod_eq_zero (mem_univ i) (by simp [hxi,hyi,jointBitWeight]), zero_mul]
    · simp [bitThinWeight,hY]
  · simp [bitThinWeight,hX]

/-- Evaluation at zero equals the success mass times the uniform disjoint
mean. Together with the derivative identity this fixes the normalization
of the thinned bilinear form. -/
theorem bit_thinning_law_zero {m : ℕ} (a b : ℝ) (k l : ℕ)
    (g : Finset (Fin m) × Finset (Fin m) → ℝ) :
    let S := ((univ : Finset (Fin m)).powersetCard k).product
      ((univ : Finset (Fin m)).powersetCard l)
    (∑ z ∈ S, bitThinningLaw a b 0 k l z * g z) =
      (∑ z ∈ S, bitThinningLaw a b 0 k l z) * 𝔼 z ∈ overlapOrbit m k l 0, g z := by
  dsimp only
  let S := ((univ : Finset (Fin m)).powersetCard k).product
    ((univ : Finset (Fin m)).powersetCard l)
  let w : Finset (Fin m) × Finset (Fin m) → ℝ := bitThinningLaw a b 0 k l
  have h (f : Finset (Fin m) × Finset (Fin m) → ℝ) :
      (∑ z ∈ S, w z * f z) = ∑ z ∈ overlapOrbit m k l 0, w z * f z := by
    change _ = ∑ z ∈ S.filter (fun z => #(z.1 ∩ z.2) = 0), w z * f z
    rw [sum_filter]
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : #(z.1 ∩ z.2) = 0
    · simp [hz]
    · have hzero : w z = 0 := bit_thinning_zero_disjoint a b k l z (Nat.pos_of_ne_zero hz)
      simp [hz,hzero]
  have hmass := h (fun _ => 1)
  simp only [mul_one] at hmass
  change (∑ z ∈ S, w z * g z) = _
  rw [h g, overlap_orbit_weighted_sum w g (bit_thinning_law_invariant a b 0 k l), ← hmass]

/-- The paper's exact centered derivative formula after thinning. The
coefficient in this formula is the total derivative weight on one-overlap
pairs. -/
theorem bit_thinning_centered_weight {m : ℕ} (a b : ℝ) (k l : ℕ)
    (g : Finset (Fin m) × Finset (Fin m) → ℝ) :
    let S := ((univ : Finset (Fin m)).powersetCard k).product ((univ : Finset (Fin m)).powersetCard l)
    let T₀ := overlapOrbit m k l 0
    let T₁ := overlapOrbit m k l 1
    let w := bitThinningSlope (m := m) a b k l
    (∑ z ∈ S, w z * g z) - (∑ z ∈ S, w z) * (𝔼 z ∈ T₀, g z) =
      (∑ z ∈ T₁, w z) * ((𝔼 z ∈ T₁, g z) - (𝔼 z ∈ T₀, g z)) :=
  overlap_orbit_centered_weight _ g (bit_thinning_slope_invariant a b k l)
    (bit_thinning_slope_support a b k l)

/-- Differentiation of the thinned bilinear form after centering by its own
success probability and the disjoint mean. -/
theorem hasDerivAt_bit_thinning_centered {m : ℕ} (a b : ℝ) (k l : ℕ)
    (g : Finset (Fin m) × Finset (Fin m) → ℝ) :
    let S := ((univ : Finset (Fin m)).powersetCard k).product ((univ : Finset (Fin m)).powersetCard l)
    let T₀ := overlapOrbit m k l 0
    let T₁ := overlapOrbit m k l 1
    HasDerivAt (fun t => (∑ z ∈ S, bitThinningLaw a b t k l z * g z) -
      (∑ z ∈ S, bitThinningLaw a b t k l z) * (𝔼 z ∈ T₀, g z))
      ((∑ z ∈ T₁, bitThinningSlope a b k l z) *
        ((𝔼 z ∈ T₁, g z) - (𝔼 z ∈ T₀, g z))) 0 := by
  dsimp only
  rw [← bit_thinning_centered_weight a b k l g]
  refine HasDerivAt.sub ?_ ?_
  · exact HasDerivAt.fun_sum fun z _ => (hasDerivAt_bit_thinning_law a b k l z).mul_const (g z)
  · exact (HasDerivAt.fun_sum fun z _ => hasDerivAt_bit_thinning_law a b k l z).mul_const _

end WindowSlices
