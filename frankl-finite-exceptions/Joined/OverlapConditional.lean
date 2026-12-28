module

public import Joined.Last.LevelsD
public import Joined.OverlapThinningNorm

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

/-- The second rows at the prescribed overlap with a specified first row. -/
def rowOverlapSlice {m : ℕ} (l j : ℕ) (X : Finset (Fin m)) : Finset (Finset (Fin m)) :=
  ((univ : Finset (Fin m)).powersetCard l).filter (fun Y => #(X ∩ Y) = j)

private theorem row_overlap_card_eq {m l j : ℕ} {X X' : Finset (Fin m)}
    (hX : X.card = X'.card) : (rowOverlapSlice l j X).card = (rowOverlapSlice l j X').card := by
  obtain ⟨e,he,_⟩ := slice_pair_orbit (Y := (∅ : Finset (Fin m))) (Y' := ∅) hX rfl (by simp)
  have h (Y : Finset (Fin m)) : Y ∈ rowOverlapSlice l j X ↔
      Y.map e.toEmbedding ∈ rowOverlapSlice l j X' := by
    simp [rowOverlapSlice,← he,← map_inter]
  apply Finset.card_bijective (fun Y : Finset (Fin m) => Y.map e.toEmbedding) ?_ ?_
  · exact (Equiv.finsetCongr e).bijective
  · exact h

/-- The uniform orbit mean is the uniform first-row expectation of the
conditional second-row means. -/
theorem overlap_orbit_expect_eq {m k l j : ℕ} (hk : k ≤ m)
    (g : Finset (Fin m) × Finset (Fin m) → ℝ) :
    (𝔼 z ∈ overlapOrbit m k l j, g z) =
      𝔼 X ∈ (univ : Finset (Fin m)).powersetCard k, 𝔼 Y ∈ rowOverlapSlice l j X, g (X,Y) := by
  classical
  let S := (univ : Finset (Fin m)).powersetCard k
  obtain ⟨X,hX⟩ : S.Nonempty := powersetCard_nonempty.mpr (by simpa using hk)
  have hcard (X' : Finset (Fin m)) (hX' : X' ∈ S) :
      (rowOverlapSlice l j X').card = (rowOverlapSlice l j X).card :=
    row_overlap_card_eq ((mem_powersetCard.mp hX').2.trans (mem_powersetCard.mp hX).2.symm)
  symm
  calc
    _ = 𝔼 XY ∈ S.sigma (rowOverlapSlice l j), g (XY.1,XY.2) :=
      Last.Lev.expect_sigma_const S (rowOverlapSlice l j) hcard (fun z => g (z.1,z.2))
    _ = _ := by
      refine expect_equiv (Equiv.sigmaEquivProd _ _) (fun z => ?_) (fun _ _ => rfl)
      simp [overlapOrbit,S,rowOverlapSlice,and_assoc]

/-- The derivative on each first row is the sum of the normalized
one-overlap difference and a multiple of the disjoint average. -/
theorem bit_thinning_conditional_centered {m k l : ℕ} {a b : ℝ} (hk : k ≤ m)
    (f : Finset (Fin m) → ℝ) (X : Finset (Fin m)) (hX : X.card = k) :
    let S := ((univ : Finset (Fin m)).powersetCard k).product
      ((univ : Finset (Fin m)).powersetCard l)
    let w := bitThinningSlope (m := m) a b k l
    (∑ Y, w (X,Y) * f Y) / uniformRankWeight m k X =
      (∑ z ∈ S, w z) * (𝔼 Y ∈ rowOverlapSlice l 0 X, f Y) +
        (∑ z ∈ overlapOrbit m k l 1, w z) *
          ((𝔼 Y ∈ rowOverlapSlice l 1 X, f Y) - (𝔼 Y ∈ rowOverlapSlice l 0 X, f Y)) := by
  classical
  let S := (univ : Finset (Fin m)).powersetCard k
  let T := (univ : Finset (Fin m)).powersetCard l
  let w := bitThinningSlope (m := m) a b k l
  let g (z : Finset (Fin m) × Finset (Fin m)) := if z.1 = X then f z.2 else 0
  let N : ℝ := m.choose k
  have hN : 0 < N := by unfold N; exact_mod_cast Nat.choose_pos hk
  have hX' : X ∈ S := mem_powersetCard.mpr ⟨subset_univ _,hX⟩
  have hmean (j : ℕ) : (𝔼 z ∈ overlapOrbit m k l j, g z) =
      (𝔼 Y ∈ rowOverlapSlice l j X, f Y) / N := by
    rw [overlap_orbit_expect_eq hk, expect_eq_sum_div_card, card_powersetCard, card_univ, Fintype.card_fin]
    have he (Z : Finset (Fin m)) :
        (𝔼 Y ∈ rowOverlapSlice l j Z, g (Z,Y)) =
          if Z = X then (𝔼 Y ∈ rowOverlapSlice l j X, f Y) else 0 := by
      by_cases h : Z = X
      · subst Z
        simp [g]
      · simp [g,h]
    simp [he,hX',S,N]
  have hsum : (∑ z ∈ S.product T, w z * g z) = ∑ Y, w (X,Y) * f Y := by
    change (∑ z ∈ S ×ˢ T, w z * g z) = _
    rw [Finset.sum_product]
    have he (Z : Finset (Fin m)) :
        (∑ Y ∈ T, w (Z,Y) * g (Z,Y)) = if Z = X then (∑ Y ∈ T, w (X,Y) * f Y) else 0 := by
      by_cases h : Z = X
      · subst Z
        simp [g]
      · simp [g,h]
    simp_rw [he]
    rw [sum_ite_eq', ite_eq_left hX']
    refine sum_subset (subset_univ _) fun Y _ hY => ?_
    have hcard : Y.card ≠ l := fun he => hY (mem_powersetCard.mpr ⟨subset_univ _,he⟩)
    have hz (y : Fin m → Bool) : bitThinWeight l y Y = 0 := by simp [bitThinWeight,hcard]
    simp [w,bitThinningSlope,hz]
  have he := bit_thinning_centered_weight a b k l g
  dsimp only at he
  change (∑ z ∈ S.product T, w z * g z) - (∑ z ∈ S.product T, w z) * _ = _ at he
  rw [hsum, hmean 0, hmean 1] at he
  dsimp only
  rw [uniformRankWeight, ite_eq_left hX]
  change _ / (1/N) = _
  field_simp [hN.ne'] at he ⊢
  linarith only [he]

theorem uniform_rank_sum {m k : ℕ} (f : Finset (Fin m) → ℝ) :
    (∑ X, uniformRankWeight m k X * f X) =
      𝔼 X ∈ (univ : Finset (Fin m)).powersetCard k, f X := by
  simp only [uniformRankWeight,ite_mul,zero_mul]
  rw [← sum_filter]
  have he : (univ.filter fun X : Finset (Fin m) => X.card = k) =
      (univ : Finset (Fin m)).powersetCard k := by ext X; simp
  rw [he,← mul_sum,one_div_mul_eq_div,expect_eq_sum_div_card,card_powersetCard,card_univ,Fintype.card_fin]

theorem finite_mean_moment {V : Type*} [Fintype V] {p : ℝ} (hp : 1 ≤ p)
    (T : Finset V) (f : V → ℝ) :
    |𝔼 y ∈ T, f y|^p ≤ 𝔼 y ∈ T, |f y|^p := by
  classical
  let w (y : V) : ℝ := if y ∈ T then 1 / (T.card : ℝ) else 0
  have he (g : V → ℝ) : (∑ y, w y * g y) = 𝔼 y ∈ T, g y := by
    simp only [w,ite_mul,zero_mul]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum, one_div_mul_eq_div,
      expect_eq_sum_div_card]
  have hw (y : V) : 0 ≤ w y := by unfold w; split_ifs <;> positivity
  have htotal : (∑ y,w y) ≤ 1 := by
    simpa only [mul_one] using (he (fun _ => 1)).le.trans
      (by
        by_cases hT : T.Nonempty
        · rw [expect_const hT]
        · rw [not_nonempty_iff_eq_empty.mp hT]; simp)
  rw [← he, ← he]
  exact submarkov_row_moment hp w f hw htotal

private theorem overlap_orbit_expect_swap {m k l j : ℕ}
    (g : Finset (Fin m) × Finset (Fin m) → ℝ) :
    (𝔼 z ∈ overlapOrbit m k l j, g z) =
      𝔼 z ∈ overlapOrbit m l k j, g (z.2,z.1) := by
  refine expect_equiv (Equiv.prodComm _ _) (fun z => ?_) (fun _ _ => rfl)
  simp [overlapOrbit,inter_comm,and_comm]

/-- Fixed-overlap averaging has operator norm at most one between the
uniform rank laws. -/
theorem row_overlap_pnorm {m k l j : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (hk : k ≤ m) (hl : l ≤ m) (f : Finset (Fin m) → ℝ) :
    weightedPNorm (uniformRankWeight m k) p (fun X => 𝔼 Y ∈ rowOverlapSlice l j X, f Y) ≤
      weightedPNorm (uniformRankWeight m l) p f := by
  classical
  unfold weightedPNorm
  rw [uniform_rank_sum,uniform_rank_sum]
  apply Real.rpow_le_rpow (expect_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)) _ (by positivity)
  calc
    _ ≤ 𝔼 X ∈ (univ : Finset (Fin m)).powersetCard k,
        𝔼 Y ∈ rowOverlapSlice l j X, |f Y|^p :=
      expect_le_expect fun X _ => finite_mean_moment hp _ f
    _ = 𝔼 Y ∈ (univ : Finset (Fin m)).powersetCard l,
        𝔼 X ∈ rowOverlapSlice k j Y, |f Y|^p := by
      rw [← overlap_orbit_expect_eq hk (fun z => |f z.2|^p),
        overlap_orbit_expect_swap,overlap_orbit_expect_eq hl]
    _ ≤ _ := by
      refine expect_le_expect fun Y _ => ?_
      by_cases h : (rowOverlapSlice k j Y).Nonempty
      · rw [expect_const h]
      · rw [not_nonempty_iff_eq_empty.mp h]
        simpa using Real.rpow_nonneg (abs_nonneg (f Y)) p

end WindowSlices
