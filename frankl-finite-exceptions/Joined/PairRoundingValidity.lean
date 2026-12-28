module

public import Joined.PairProjectionWindow
public import Joined.PairRoundingFields
public import Joined.PairRoundingGeometry

@[expose] public section

open Finset Window Filter
open scoped BigOperators Topology

namespace WindowRanks

/-- The pair field has exactly four aggregate ranks and two private
ranks per unit of cutoff width. -/
theorem pair_rounding_field_count (D : PairCutoffSequence) (i : ℕ) :
    (pairRoundingFields D).count i = 6*D.M i := by
  unfold pairRoundingFields
  change Fintype.card (PairFieldIndex (D.M i)) = _
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe,Int.card_Ioc,Int.card_Ioc]
  omega

set_option maxHeartbeats 420000

/-- The actual projection meets the corrected rounding field
hypotheses once its sum of hidden deviations is controlled. The
short rectangle and field bounds are supplied by the original
window geometry. -/
theorem pair_rounding_fields_valid_of_deviation (D : PairCutoffSequence) (c₁ : ℝ)
    (hc : 0 < c₁) (hD : D.Valid c₁) (S R : ℕ → ℝ)
    (hRect : ∀ᶠ i in atTop,
      let b := Split.pure (D.s.params i) (D.K i)
      (D.M i : ℝ) ≤ R i ∧ R i ≤ (b.K : ℝ)/6 ∧ R i ≤ (b.g : ℝ)/6)
    (C : ℝ) (hC : 0 < C)
    (hDev : ∀ᶠ i in atTop, ∑ j, ((pairRoundingFields D).field i j).deviation
      (Split.pure (D.s.params i) (D.K i)) ≤ C*S i)
    (hS : ∀ᶠ i in atTop, 0 ≤ S i) : (pairRoundingFields D).Valid S R := by
  let c := min 1 c₁/2
  have hc' : 0 < c := div_pos (lt_min (by norm_num) hc) (by norm_num)
  refine ⟨max 6 C,c,lt_of_lt_of_le (by norm_num) (le_max_left _ _),hc',?_⟩
  filter_upwards [pair_window_room D c₁ hc hD 6,hD.2.2.1.2.1,hD.2.2.2.2,hRect,hDev,hS]
    with i hRoom hg hf hRI hDev hS
  let b := Split.pure (D.s.params i) (D.K i)
  let f := D.tests i
  obtain ⟨hm,_,_,hKi,hgi,hKM,hgM⟩ := hRoom
  change 6*(D.M i+1) ≤ b.K at hKM
  change 6*(D.M i+1) ≤ b.g at hgM
  refine ⟨?_,hDev.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hS),?_⟩
  · rw [pair_rounding_field_count,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hRI.1 (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ((Nat.cast_nonneg (α := ℝ) _).trans hRI.1))
  · intro j
    let u := (Fintype.equivFin (PairFieldIndex (D.M i))).symm j
    have hField : (pairRoundingFields D).field i j = signedPairRankField f u := rfl
    simp only [hField]
    cases hU : u with
    | inl z =>
      have hZ : |(z : ℤ)| ≤ 2*(D.M i : ℤ) :=
        abs_le.mpr ⟨(mem_Ioc.mp z.property).1.le,(mem_Ioc.mp z.property).2⟩
      have hGeom (X : Row (D.s.params i).n)
          (hX : |(prefixCount b.m X : ℝ)-b.K| ≤ R i)
          (hY : |((X.card-prefixCount b.m X : ℕ) : ℝ)-b.g| ≤ R i) :=
        pair_rounding_hidden_geometry f hm c₁ (R i) hc hg hKM hgM hKi hgi
          hRI.2.1 hRI.2.2 .contains z.val hZ X hX hY
      have hI' : c*(D.K i : ℝ) ≤ (pairContainingField f z.val).insideSize := by
        change c*(b.K : ℝ) ≤ ((2*(b.K : ℤ)+z.val).toNat : ℝ)
        have hCast : (((2*(b.K : ℤ)+z.val).toNat : ℕ) : ℤ) = 2*(b.K : ℤ)+z.val :=
          Int.toNat_of_nonneg (by have := (abs_le.mp hZ).1; omega)
        have hK' : (6 : ℝ)*((D.M i : ℝ)+1) ≤ b.K := by exact_mod_cast hKM
        have hz' : -(2*(D.M i : ℝ)) ≤ (z.val : ℝ) := by exact_mod_cast (abs_le.mp hZ).1
        have hC₁ : c ≤ 1/2 := div_le_div_of_nonneg_right (min_le_left 1 c₁) (by norm_num)
        have hI := mul_le_mul_of_nonneg_right hC₁ (by positivity : 0 ≤ (b.K : ℝ))
        have hRe : (((2*(b.K : ℤ)+z.val).toNat : ℕ) : ℝ) = 2*(b.K : ℝ)+z.val := by exact_mod_cast hCast
        linarith only [hK',hz',hI,hRe]
      have hO' : c*(D.K i : ℝ) ≤ (pairContainingField f z.val).outsideSize := by
        change c*(b.K : ℝ) ≤ ((2*(b.g : ℤ)-z.val).toNat : ℝ)
        have hCast : (((2*(b.g : ℤ)-z.val).toNat : ℕ) : ℤ) = 2*(b.g : ℤ)-z.val :=
          Int.toNat_of_nonneg (by have := (abs_le.mp hZ).2; omega)
        have hG' : (6 : ℝ)*((D.M i : ℝ)+1) ≤ b.g := by exact_mod_cast hgM
        have hz' : (z.val : ℝ) ≤ 2*(D.M i : ℝ) := by exact_mod_cast (abs_le.mp hZ).2
        have hC₁ := (mul_le_mul_of_nonneg_right (min_le_right 1 c₁)
          (by positivity : 0 ≤ (b.K : ℝ))).trans hg
        have hRe : (((2*(b.g : ℤ)-z.val).toNat : ℕ) : ℝ) = 2*(b.g : ℝ)-z.val := by exact_mod_cast hCast
        dsimp only [c]
        linarith only [hG',hz',hC₁,hRe]
      simp only [signedPairRankField,Sum.elim_inl]
      refine ⟨fun A => ?_,hI',hO',fun X hX hY => ?_⟩
      · have ht := frozen_aggregate_trial_probability f hf z.val A
        exact abs_le.mpr ⟨le_trans (by norm_num) ht.1,ht.2⟩
      · simpa [pairRankField,pairContainingField,pairAvoidingField,c,Split.pure] using (hGeom X hX hY).2.2
    | inr z =>
      have hZ : |(z : ℤ)| ≤ (D.M i : ℤ) :=
        abs_le.mpr ⟨(mem_Ioc.mp z.property).1.le,(mem_Ioc.mp z.property).2⟩
      have hGeom (X : Row (D.s.params i).n)
          (hX : |(prefixCount b.m X : ℝ)-b.K| ≤ R i)
          (hY : |((X.card-prefixCount b.m X : ℕ) : ℝ)-b.g| ≤ R i) :=
        pair_rounding_hidden_geometry f hm c₁ (R i) hc hg hKM hgM hKi hgi
          hRI.2.1 hRI.2.2 .avoids z.val hZ X hX hY
      obtain ⟨hL,hU'⟩ := abs_le.mp hZ
      have hCastI : ((((b.K : ℤ)+z.val).toNat : ℕ) : ℤ) = (b.K : ℤ)+z.val := Int.toNat_of_nonneg (by omega)
      have hCastO : ((((b.g : ℤ)-z.val).toNat : ℕ) : ℤ) = (b.g : ℤ)-z.val := Int.toNat_of_nonneg (by omega)
      have hReI : ((((b.K : ℤ)+z.val).toNat : ℕ) : ℝ) = (b.K : ℝ)+z.val := by exact_mod_cast hCastI
      have hReO : ((((b.g : ℤ)-z.val).toNat : ℕ) : ℝ) = (b.g : ℝ)-z.val := by exact_mod_cast hCastO
      have hk' : (6 : ℝ)*((D.M i : ℝ)+1) ≤ b.K := by exact_mod_cast hKM
      have hg' : (6 : ℝ)*((D.M i : ℝ)+1) ≤ b.g := by exact_mod_cast hgM
      have hz₁ : -(D.M i : ℝ) ≤ (z.val : ℝ) := by exact_mod_cast hL
      have hz₂ : (z.val : ℝ) ≤ D.M i := by exact_mod_cast hU'
      have hC₁ : c ≤ 1/2 := div_le_div_of_nonneg_right (min_le_left 1 c₁) (by norm_num)
      have hI' := mul_le_mul_of_nonneg_right hC₁ (by positivity : 0 ≤ (b.K : ℝ))
      have hO' := (mul_le_mul_of_nonneg_right (min_le_right 1 c₁)
        (by positivity : 0 ≤ (b.K : ℝ))).trans hg
      simp only [signedPairRankField,Sum.elim_inr]
      refine ⟨fun A => ?_,?_,?_,fun X hX hY => ?_⟩
      · have ht := private_rank_mean_mem_unit f hf z.val A
        change |-private_rank_mean f z.val A| ≤ 1
        rw [abs_neg]
        exact abs_le.mpr ⟨le_trans (by norm_num) ht.1,ht.2⟩
      · change c*(b.K : ℝ) ≤ (((b.K : ℤ)+z.val).toNat : ℝ)
        linarith only [hI',hk',hz₁,hReI]
      · change c*(b.K : ℝ) ≤ (((b.g : ℤ)-z.val).toNat : ℝ)
        dsimp only [c]
        linarith only [hO',hg',hz₂,hReO]
      · rw [conditional_rows_test_update]
        simpa [pairRankField,pairContainingField,pairAvoidingField,c,Split.pure] using (hGeom X hX hY).2.2

end WindowRanks
