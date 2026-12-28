module

public import Joined.OverlapDerivative
public import Joined.OverlapLevels

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

noncomputable def bitDeviation (a : ℝ) : ℝ := Real.sqrt (a*(1-a))

private theorem bitDeviation_pos {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    0 < bitDeviation a := Real.sqrt_pos.2 (mul_pos ha (sub_pos.mpr ha'))

/-- Correlation of the two bits at the specified double-label mass. -/
noncomputable def bitCorrelation (a b t : ℝ) : ℝ :=
  (t-a*b) / (bitDeviation a * bitDeviation b)

private theorem cube_weight_pos {n : ℕ} {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (x : Fin n → Bool) : 0 < bitCubeWeight a x := by
  apply prod_pos
  intro i _
  cases x i <;> simp [bernoulliWeight] <;> linarith

/-- The normalized bit-field derivative acts between the two weighted
cubes by the derivative of the correlation multiplier. -/
theorem bit_field_slope_normalized_monomial {n : ℕ} {a b : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (S : Finset (Fin n)) (x : Fin n → Bool) :
    (∑ y, bitFieldSlope a b x y * normalizedBitMonomial b S y) / bitCubeWeight a x =
      ((S.card : ℝ) * (bitCorrelation a b 0)^(S.card-1) /
        (bitDeviation a * bitDeviation b)) * normalizedBitMonomial a S x := by
  let α := bitDeviation a
  let β := bitDeviation b
  have hα : 0 < α := bitDeviation_pos ha ha'
  have hβ : 0 < β := bitDeviation_pos hb hb'
  have hα₂ : α^2 = a*(1-a) := Real.sq_sqrt (mul_nonneg ha.le (sub_nonneg.mpr ha'.le))
  have he : (fun t => ∑ y, (∏ i, jointBitWeight a b t (x i) (y i)) *
      normalizedBitMonomial b S y) =
      fun t => bitCubeWeight a x * ((bitCorrelation a b t)^S.card *
        normalizedBitMonomial a S x) := by
    funext t
    simp only [normalizedBitMonomial, ← mul_div_assoc]
    change (∑ y, ((∏ i, jointBitWeight a b t (x i) (y i)) * bitMonomial b S y) /
      β^S.card) = _
    rw [← sum_div, joint_bit_conditional_monomial a b t ha ha' S x]
    unfold bitCorrelation
    change bitCubeWeight a x * (((t-a*b)/(a*(1-a)))^S.card * bitMonomial a S x) /
      β^S.card = bitCubeWeight a x *
        (((t-a*b)/(α*β))^S.card * bitMonomial a S x) / α^S.card
    rw [← hα₂]
    simp only [sq, div_pow, mul_pow]
    field_simp [pow_ne_zero _ hα.ne',pow_ne_zero _ hβ.ne']
    <;> ring
  have h₁ := HasDerivAt.fun_sum (u := (univ : Finset (Fin n → Bool)))
    (fun y _ => (hasDerivAt_bit_field a b x y).mul_const (normalizedBitMonomial b S y))
  rw [he] at h₁
  have hbase : HasDerivAt (bitCorrelation a b) (1/(α*β)) 0 :=
    (HasDerivAt.sub_const (a*b) (hasDerivAt_id' (0:ℝ))).div_const (α*β)
  have h₂ := ((hbase.fun_pow S.card).mul_const (normalizedBitMonomial a S x)).const_mul
    (bitCubeWeight a x)
  rw [h₁.unique h₂]
  change _ = ((S.card : ℝ) * (bitCorrelation a b 0)^(S.card-1) / (α*β)) *
    normalizedBitMonomial a S x
  field_simp [(cube_weight_pos ha ha' x).ne',hα.ne',hβ.ne']
  <;> ring

/-- The pointwise conditional derivative, expressed as a finite sum of
weighted homogeneous levels. -/
theorem bit_field_slope_levels {n : ℕ} {a b : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    (∑ y, bitFieldSlope a b x y * f y) / bitCubeWeight a x =
      ∑ j ∈ range (n+1), ((j : ℝ) * (bitCorrelation a b 0)^(j-1) /
        (bitDeviation a * bitDeviation b)) * bitLevelTransfer a b j f x := by
  classical
  let F (j : ℕ) : ℝ := (j : ℝ) * (bitCorrelation a b 0)^(j-1) /
    (bitDeviation a * bitDeviation b)
  have hf (y : Fin n → Bool) : bitFieldSlope a b x y * f y =
      ∑ S, normalizedBitCoefficient b f S *
        (bitFieldSlope a b x y * normalizedBitMonomial b S y) := by
    conv_lhs => arg 2; rw [normalized_bit_cube_expansion b hb hb' f y]
    rw [mul_sum]
    exact sum_congr rfl fun S _ => by ring
  calc
    _ = ∑ S, normalizedBitCoefficient b f S *
        ((∑ y, bitFieldSlope a b x y * normalizedBitMonomial b S y) / bitCubeWeight a x) := by
      simp_rw [hf]
      rw [sum_comm, sum_div]
      refine sum_congr rfl fun S _ => ?_
      rw [← mul_sum, mul_div_assoc]
    _ = ∑ S, F S.card * (normalizedBitCoefficient b f S * normalizedBitMonomial a S x) := by
      simp only [bit_field_slope_normalized_monomial ha ha' hb hb']
      exact sum_congr rfl fun S _ => by unfold F; ring
    _ = _ := by
      change _ = ∑ j ∈ range (n+1), F j * bitLevelTransfer a b j f x
      simp only [bitLevelTransfer, mul_sum, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun S _ => ?_
      have hcard : S.card ∈ range (n+1) := mem_range.mpr (Nat.lt_succ_of_le (by
        simpa using (card_le_univ S)))
      rw [sum_eq_single_of_mem S.card hcard]
      · simp
      · intro j _ h
        have h' : S.card ≠ j := Ne.symm h
        simp [h']

private theorem bit_gain_scale (j : ℕ) :
    1 / ((1/20 : ℝ)^j) ^ (1/64 : ℝ) ≤ (9/8 : ℝ)^j := by
  have hbase : (20 : ℝ)^(1/64 : ℝ) ≤ 9/8 := by
    apply le_of_pow_le_pow_left₀ (by decide : 64 ≠ 0) (by norm_num : (0:ℝ) ≤ 9/8)
    rw [← Real.rpow_natCast ((20:ℝ)^(1/64 : ℝ)) 64, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 20)]
    norm_num
  have he : 1 / ((1/20 : ℝ)^j) ^ (1/64 : ℝ) = ((20 : ℝ)^(1/64 : ℝ))^j := by
    rw [show (1/20 : ℝ) = (20 : ℝ)⁻¹ by norm_num, inv_pow,
      Real.inv_rpow (by positivity), one_div, inv_inv, ← Real.rpow_natCast (20:ℝ) j,
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 20),
      mul_comm (j : ℝ), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 20), Real.rpow_natCast]
  rw [he]
  exact pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hbase j

/-- The bit-field derivative has a dimension-independent (L^2\)-to-(L^{256/127})
operator norm when the marginal atoms and the zero-double correlation
are in the range used by the finite-population argument of §2.9. -/
theorem bit_field_slope_operator_gain {n : ℕ} {a b : ℝ}
    (ha₀ : 1/16 ≤ a) (ha₁ : a ≤ 15/16) (hb₀ : 1/16 ≤ b) (hb₁ : b ≤ 15/16)
    (hρ : |bitCorrelation a b 0| ≤ 55/64) (f : (Fin n → Bool) → ℝ) :
    weightedPNorm (bitCubeWeight a) (256/127)
      (fun x => (∑ y, bitFieldSlope a b x y * f y) / bitCubeWeight a x) ≤
      ((9/8 : ℝ) / (1-495/512)^2) *
        (Real.sqrt (∑ y, bitCubeWeight b y * (f y)^2) / (bitDeviation a * bitDeviation b)) := by
  have ha : 0 < a := by linarith
  have ha' : a < 1 := by linarith
  have hb : 0 < b := by linarith
  have hb' : b < 1 := by linarith
  let v := bitDeviation a * bitDeviation b
  have hv : 0 < v := mul_pos (bitDeviation_pos ha ha') (bitDeviation_pos hb hb')
  let q : ℝ := 495/512
  have hq : 0 ≤ q := by norm_num [q]
  have hq' : q < 1 := by norm_num [q]
  let M := Real.sqrt (∑ y, bitCubeWeight b y * (f y)^2)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  let F (j : ℕ) : ℝ := (j : ℝ) * (bitCorrelation a b 0)^(j-1) / v
  have hμ (x : Fin n → Bool) : 0 ≤ bitCubeWeight a x := (cube_weight_pos ha ha' x).le
  have hstep (j : ℕ) : weightedPNorm (bitCubeWeight a) (256/127)
      (fun x => F (j+1) * bitLevelTransfer a b (j+1) f x) ≤
        ((9/8 : ℝ) * (M/v)) * ((j+1 : ℝ) * q^j) := by
    rw [weighted_pnorm_smul _ hμ (by norm_num)]
    refine (mul_le_mul_of_nonneg_left (bit_level_transfer_gain a b ha₀ ha₁ hb hb' _ f)
      (abs_nonneg _)).trans ?_
    change |F (j+1)| * (M / ((1/20 : ℝ)^(j+1))^(1/64 : ℝ)) ≤ _
    have hscale := mul_le_mul_of_nonneg_left (bit_gain_scale (j+1)) hM
    rw [mul_one_div] at hscale
    refine (mul_le_mul_of_nonneg_left hscale (abs_nonneg _)).trans ?_
    unfold F
    rw [Nat.add_sub_cancel, abs_div, abs_of_pos hv, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ((j+1 : ℕ) : ℝ)), abs_pow, pow_succ]
    have hgeom : |bitCorrelation a b 0|^j * (9/8 : ℝ)^j ≤ q^j := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity) _ _
      exact (mul_le_mul_of_nonneg_right hρ (by norm_num : (0:ℝ) ≤ 9/8)).trans_eq (by norm_num [q])
    calc
      _ = (((9/8 : ℝ) * (M/v)) * ((j+1 : ℝ))) *
          (|bitCorrelation a b 0|^j * (9/8 : ℝ)^j) := by push_cast; ring
      _ ≤ _ := by
        rw [mul_assoc ((9/8 : ℝ)*(M/v))]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hgeom (by positivity)) (by positivity)
  have he (x : Fin n → Bool) : (∑ y, bitFieldSlope a b x y * f y) / bitCubeWeight a x =
      ∑ j ∈ range (n+1), F j * bitLevelTransfer a b j f x :=
    bit_field_slope_levels ha ha' hb hb' f x
  simp_rw [he]
  calc
    _ ≤ ∑ j ∈ range (n+1), weightedPNorm (bitCubeWeight a) (256/127)
        (fun x => F j * bitLevelTransfer a b j f x) := weighted_pnorm_sum _ hμ (by norm_num) _ _
    _ ≤ ∑ j ∈ range n, ((9/8 : ℝ) * (M/v)) * ((j+1 : ℝ)*q^j) := by
      rw [Finset.sum_range_succ']
      have hzero : weightedPNorm (bitCubeWeight a) (256/127)
          (fun x => F 0 * bitLevelTransfer a b 0 f x) = 0 := by
        rw [weighted_pnorm_smul _ hμ (by norm_num)]
        simp [F]
      rw [hzero, add_zero]
      exact sum_le_sum fun j _ => hstep j
    _ ≤ _ := by
      rw [← mul_sum]
      change (9/8 : ℝ)*(M/v) * _ ≤ _
      exact (mul_le_mul_of_nonneg_left (geometric_derivative_sum_le n q hq hq') (by positivity)).trans_eq
        (by unfold q; ring)

end WindowSlices
