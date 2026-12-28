module

public import Joined.OverlapThinning

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

/-- Conditional probability of exactly one overlap after thinning the
specified bit fields. -/
noncomputable def thinnedOverlapMass {m : ℕ} (k l : ℕ) (x y : Fin m → Bool) : ℝ :=
  ∑ z ∈ overlapOrbit m k l 1, bitThinWeight k x z.1 * bitThinWeight l y z.2

private theorem bitThinWeight_nonneg {m k : ℕ} (x : Fin m → Bool) (X : Finset (Fin m)) :
    0 ≤ bitThinWeight k x X := by
  unfold bitThinWeight
  split_ifs <;> positivity

private theorem thinnedOverlapMass_nonneg {m k l : ℕ} (x y : Fin m → Bool) :
    0 ≤ thinnedOverlapMass k l x y :=
  sum_nonneg fun z _ => mul_nonneg (bitThinWeight_nonneg x z.1) (bitThinWeight_nonneg y z.2)

private theorem thinnedOverlapMass_zero {m k l : ℕ} (x y : Fin m → Bool)
    (hxy : bitFieldSupport x ∩ bitFieldSupport y = ∅) :
    thinnedOverlapMass k l x y = 0 := by
  unfold thinnedOverlapMass
  refine sum_eq_zero fun z hz => ?_
  have hcard : #(z.1 ∩ z.2) = 1 := (mem_filter.mp hz).2
  have hno : ¬ (z.1 ⊆ bitFieldSupport x ∧ z.2 ⊆ bitFieldSupport y) := by
    intro ⟨hx,hy⟩
    have hh : z.1 ∩ z.2 ⊆ ∅ := hxy ▸ inter_subset_inter hx hy
    have : #(z.1 ∩ z.2) = 0 := by rw [subset_empty.mp hh,card_empty]
    omega
  by_cases hx : z.1 ⊆ bitFieldSupport x
  · have hy : ¬ z.2 ⊆ bitFieldSupport y := fun hy => hno ⟨hx,hy⟩
    simp [bitThinWeight,hy]
  · simp [bitThinWeight,hx]

private theorem joint_zero_weight_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b ≤ 1) (x y : Bool) : 0 ≤ jointBitWeight a b 0 x y := by
  cases x <;> cases y <;> simp [jointBitWeight] <;> linarith

private theorem bit_slope_mul_overlap_nonneg {m k l : ℕ} (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1) (x y : Fin m → Bool) :
    0 ≤ bitFieldSlope a b x y * thinnedOverlapMass k l x y := by
  let U := bitFieldSupport x ∩ bitFieldSupport y
  have hbit (i : Fin m) (hi : i ∈ U) : x i = true ∧ y i = true :=
    ⟨(mem_filter.mp (mem_inter.mp hi).1).2, (mem_filter.mp (mem_inter.mp hi).2).2⟩
  by_cases hu : U = ∅
  · rw [thinnedOverlapMass_zero x y hu, mul_zero]
  · have hup : U.Nonempty := nonempty_iff_ne_empty.mpr hu
    by_cases hc : #U ≤ 1
    · obtain ⟨i,hi⟩ := hup
      obtain ⟨hx,hy⟩ := hbit i hi
      rw [bit_field_slope_one_double a b x y hx hy]
      exact mul_nonneg (prod_nonneg fun j _ => joint_zero_weight_nonneg a b ha hb hab (x j) (y j))
        (thinnedOverlapMass_nonneg x y)
    · obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (by omega : 1 < #U)
      obtain ⟨hxi,hyi⟩ := hbit i hi
      obtain ⟨hxj,hyj⟩ := hbit j hj
      rw [bit_field_slope_two_doubles a b x y hij hxi hyi hxj hyj, zero_mul]

/-- A bit pair is good for a marked label if that label is its only double
label, both thinnings can succeed, and both retain at least half their
available labels. -/
def goodThinningField {m : ℕ} (k l : ℕ) (i : Fin m) (x y : Fin m → Bool) : Prop :=
  bitFieldSupport x ∩ bitFieldSupport y = {i} ∧
    k ≤ (bitFieldSupport x).card ∧ (bitFieldSupport x).card ≤ k+k ∧
    l ≤ (bitFieldSupport y).card ∧ (bitFieldSupport y).card ≤ l+l

open Classical in
/-- Weight of good fields with a prescribed double label, measured by the
independent zero-double law on all the other labels. -/
noncomputable def markedGoodWeight {m : ℕ} (a b : ℝ) (k l : ℕ) (i : Fin m)
    (x y : Fin m → Bool) : ℝ :=
  if goodThinningField k l i x y then
    ∏ j ∈ (univ : Finset (Fin m)).erase i, jointBitWeight a b 0 (x j) (y j) else 0

private theorem goodThinningField_mass {m k l : ℕ} (x y : Fin m → Bool) {i : Fin m}
    (hg : goodThinningField k l i x y) : 1/4 ≤ thinnedOverlapMass k l x y := by
  obtain ⟨hxy,hk,hk',hl,hl'⟩ := hg
  have hi : i ∈ bitFieldSupport x ∩ bitFieldSupport y := by simp [hxy]
  have hX : (0 : ℝ) < (bitFieldSupport x).card :=
    by exact_mod_cast card_pos.mpr ⟨i,(mem_inter.mp hi).1⟩
  have hY : (0 : ℝ) < (bitFieldSupport y).card :=
    by exact_mod_cast card_pos.mpr ⟨i,(mem_inter.mp hi).2⟩
  have hp : (1/2 : ℝ) ≤ (k : ℝ) / (bitFieldSupport x).card := by
    rw [le_div_iff₀ hX]
    have h : ((bitFieldSupport x).card : ℝ) ≤ (k : ℝ)+k := by exact_mod_cast hk'
    linarith
  have hq : (1/2 : ℝ) ≤ (l : ℝ) / (bitFieldSupport y).card := by
    rw [le_div_iff₀ hY]
    have h : ((bitFieldSupport y).card : ℝ) ≤ (l : ℝ)+l := by exact_mod_cast hl'
    linarith
  unfold thinnedOverlapMass
  rw [bit_thinning_one_overlap_given_double x y hk hl hxy]
  have hpq := mul_le_mul hp hq (by norm_num) (by linarith)
  norm_num at hpq
  exact hpq

private theorem field_overlap_ge_marked {m k l : ℕ} (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1) (x y : Fin m → Bool) :
    (∑ i, markedGoodWeight a b k l i x y) / 4 ≤
      bitFieldSlope a b x y * thinnedOverlapMass k l x y := by
  classical
  by_cases hgood : ∃ i, goodThinningField k l i x y
  · obtain ⟨i,hi⟩ := hgood
    have hxy := hi.1
    have hmem : i ∈ bitFieldSupport x ∩ bitFieldSupport y := by simp [hxy]
    have hx := (mem_filter.mp (mem_inter.mp hmem).1).2
    have hy := (mem_filter.mp (mem_inter.mp hmem).2).2
    have hs : (∑ j, markedGoodWeight a b k l j x y) = markedGoodWeight a b k l i x y := by
      refine sum_eq_single i (fun j _ hji => ?_) (by simp)
      by_cases hj : goodThinningField k l j x y
      · have : ({i} : Finset (Fin m)) = {j} := hxy.symm.trans hj.1
        exact (hji (by simpa using this.symm)).elim
      · simp [markedGoodWeight,hj]
    rw [hs, markedGoodWeight, ite_eq_left hi, bit_field_slope_one_double a b x y hx hy]
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa using goodThinningField_mass x y hi)
      (prod_nonneg fun j _ => joint_zero_weight_nonneg a b ha hb hab (x j) (y j))
  · have hs : (∑ i, markedGoodWeight a b k l i x y) = 0 :=
      sum_eq_zero fun i _ => by
        have hi : ¬ goodThinningField k l i x y := fun h => hgood ⟨i,h⟩
        simp [markedGoodWeight, hi]
    rw [hs,zero_div]
    exact bit_slope_mul_overlap_nonneg a b ha hb hab x y

/-- The one-overlap coefficient is at least (m/8) once the good marked
event has probability at least (1/2) for every label. -/
theorem bit_thinning_one_overlap_coefficient_lower {m k l : ℕ} (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1)
    (hgood : ∀ i : Fin m, 1/2 ≤ ∑ x : Fin m → Bool, ∑ y : Fin m → Bool,
      markedGoodWeight a b k l i x y) :
    (m : ℝ) / 8 ≤ ∑ z ∈ overlapOrbit m k l 1, bitThinningSlope a b k l z := by
  have hchange :
      (∑ z ∈ overlapOrbit m k l 1, bitThinningSlope a b k l z) =
        ∑ x : Fin m → Bool, ∑ y : Fin m → Bool, bitFieldSlope a b x y * thinnedOverlapMass k l x y := by
    simp only [bitThinningSlope,thinnedOverlapMass,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_comm
  rw [hchange]
  calc
    _ = (∑ _i : Fin m, (1/2 : ℝ)) / 4 := by simp; ring
    _ ≤ (∑ i : Fin m, ∑ x : Fin m → Bool, ∑ y : Fin m → Bool,
      markedGoodWeight a b k l i x y) / 4 :=
        div_le_div_of_nonneg_right (sum_le_sum fun i _ => hgood i) (by norm_num)
    _ = ∑ x : Fin m → Bool, ∑ y : Fin m → Bool,
        (∑ i : Fin m, markedGoodWeight a b k l i x y) / 4 := by
      simp only [sum_div]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_comm
    _ ≤ _ := sum_le_sum fun x _ => sum_le_sum fun y _ =>
      field_overlap_ge_marked a b ha hb hab x y

end WindowSlices
