module

public import Joined.OverlapConditional
public import Joined.OverlapGood

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

private theorem norm_uniform_monotone_to_two {m k : ℕ} (hk : k ≤ m)
    {p : ℝ} (hp : 2 ≤ p) (f : Finset (Fin m) → ℝ) :
    weightedPNorm (uniformRankWeight m k) 2 f ≤ weightedPNorm (uniformRankWeight m k) p f := by
  let A := ∑ X, uniformRankWeight m k X * (f X)^2
  let B := ∑ X, uniformRankWeight m k X * |f X|^p
  have hw (X : Finset (Fin m)) : 0 ≤ uniformRankWeight m k X := by
    unfold uniformRankWeight
    split_ifs <;> positivity
  have hA : 0 ≤ A := sum_nonneg fun X _ => mul_nonneg (hw X) (sq_nonneg _)
  have hsum : (∑ X, uniformRankWeight m k X) = 1 := by
    have h := uniform_rank_sum (m := m) (k := k) (fun _ => (1 : ℝ))
    have hs : ((univ : Finset (Fin m)).powersetCard k).Nonempty :=
      powersetCard_nonempty.mpr (by simpa using hk)
    simpa [expect_const hs] using h
  have h := Real.rpow_arith_mean_le_arith_mean_rpow univ (uniformRankWeight m k)
    (fun X => (f X)^2) (fun X _ => hw X) hsum (fun X _ => sq_nonneg _)
    (show 1 ≤ p/2 by linarith)
  have he (X : Finset (Fin m)) : ((f X)^2)^(p/2 : ℝ) = |f X|^p := by
    rw [← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg _) 2]
    congr 1
    push_cast
    ring
  simp_rw [he] at h
  have hp' : 0 < p := by linarith
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg hA _) h (by positivity : 0 ≤ (1/p : ℝ))
  change (A^(p/2 : ℝ))^(1/p : ℝ) ≤ B^(1/p : ℝ) at hh
  rw [← Real.rpow_mul hA, show p/2*(1/p) = (1/2 : ℝ) by field_simp] at hh
  simpa only [weightedPNorm, Real.rpow_two, sq_abs, A, B] using hh

private theorem uniform_rank_norm_one {m k : ℕ} (hk : k ≤ m) {p : ℝ} :
    weightedPNorm (uniformRankWeight m k) p (fun _ => 1) = 1 := by
  have he : ((univ : Finset (Fin m)).powersetCard k).Nonempty :=
    powersetCard_nonempty.mpr (by simpa using hk)
  simp only [weightedPNorm, abs_one, Real.one_rpow, uniform_rank_sum, expect_const he]

private theorem uniform_rank_abs_mean {m k : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (f : Finset (Fin m) → ℝ) :
    |∑ X, uniformRankWeight m k X * f X| ≤ weightedPNorm (uniformRankWeight m k) p f := by
  have hp' : 0 < p := by linarith
  rw [uniform_rank_sum,weightedPNorm,uniform_rank_sum]
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _)
    (finite_mean_moment hp ((univ : Finset (Fin m)).powersetCard k) f)
    (by positivity : 0 ≤ (1/p : ℝ))
  rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp'.ne', Real.rpow_one] at hh
  exact hh

private theorem thinning_slope_zero_first_wrong_rank {m k l : ℕ} (a b : ℝ)
    {X Y : Finset (Fin m)} (hx : X.card ≠ k) :
    bitThinningSlope a b k l (X,Y) = 0 := by
  simp [bitThinningSlope,bitThinWeight,hx]

private theorem thinning_slope_zero_second_wrong_rank {m k l : ℕ} (a b : ℝ)
    {X Y : Finset (Fin m)} (hy : Y.card ≠ l) :
    bitThinningSlope a b k l (X,Y) = 0 := by
  simp [bitThinningSlope,bitThinWeight,hy]

private theorem derivative_mass_eq_integral {m k l : ℕ} (a b : ℝ) (hk : k ≤ m) :
    let w := bitThinningSlope (m := m) a b k l
    let S := (univ : Finset (Fin m)).powersetCard k
    let T := (univ : Finset (Fin m)).powersetCard l
    (∑ z ∈ S ×ˢ T, w z) =
      ∑ X, uniformRankWeight m k X * ((∑ Y, w (X,Y)) / uniformRankWeight m k X) := by
  classical
  dsimp only
  rw [Finset.sum_product]
  let S := (univ : Finset (Fin m)).powersetCard k
  let T := (univ : Finset (Fin m)).powersetCard l
  let w := bitThinningSlope (m := m) a b k l
  change (∑ X ∈ S, ∑ Y ∈ T, w (X,Y)) = _
  have hN : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hk
  have he (X : Finset (Fin m)) : uniformRankWeight m k X * ((∑ Y, w (X,Y)) / uniformRankWeight m k X) =
      if X ∈ S then ∑ Y ∈ T, w (X,Y) else 0 := by
    by_cases hX : X ∈ S
    · have hx := (mem_powersetCard.mp hX).2
      have hw : uniformRankWeight m k X ≠ 0 := by simp [uniformRankWeight,hx,hN.ne']
      rw [mul_div_cancel₀ _ hw,ite_eq_left hX]
      symm
      exact sum_subset (subset_univ _) fun Y _ hY =>
        thinning_slope_zero_second_wrong_rank a b
          (fun hy => hY (mem_powersetCard.mpr ⟨subset_univ _,hy⟩))
    · have hx : X.card ≠ k := fun hx => hX (mem_powersetCard.mpr ⟨subset_univ _,hx⟩)
      simp [uniformRankWeight,hx,hX]
  change (∑ X ∈ S, ∑ Y ∈ T, w (X,Y)) =
    ∑ X, uniformRankWeight m k X * ((∑ Y, w (X,Y)) / uniformRankWeight m k X)
  simp_rw [he]
  rw [← sum_filter, filter_mem_eq_inter,univ_inter]

/-- Dense-population estimate for the one-overlap difference at the
superquadratic exponent, under the explicit bit-marginal conditions. -/
theorem dense_overlap_pnorm_gain {n k l : ℕ} (hk₀ : 1000 ≤ k) (hl₀ : 1000 ≤ l)
    (hk : k ≤ n+1) (hl : l ≤ n+1) (a b : ℝ)
    (ha : (n+1 : ℝ)*a = (11/10)*(k : ℝ)) (hb : (n+1 : ℝ)*b = (11/10)*(l : ℝ))
    (ha₀ : 1/16 ≤ a) (ha₁ : a ≤ 15/16) (hb₀ : 1/16 ≤ b) (hb₁ : b ≤ 15/16)
    (hab : a+b ≤ 1) (hρ : |bitCorrelation a b 0| ≤ 55/64) (f : Finset (Fin (n+1)) → ℝ) :
    weightedPNorm (uniformRankWeight (n+1) k) (256/127) (fun X =>
      (𝔼 Y ∈ rowOverlapSlice l 1 X, f Y) - (𝔼 Y ∈ rowOverlapSlice l 0 X, f Y)) ≤
      16 * (((9/8 : ℝ) / (1-495/512)^2) / (bitDeviation a * bitDeviation b)) /
        ((n+1 : ℕ) : ℝ) * weightedPNorm (uniformRankWeight (n+1) l) (256/127) f := by
  classical
  let μ := uniformRankWeight (n+1) k
  let ν := uniformRankWeight (n+1) l
  let p : ℝ := 256/127
  let w := bitThinningSlope (m := n+1) a b k l
  let D (f : Finset (Fin (n+1)) → ℝ) (X : Finset (Fin (n+1))) := (∑ Y, w (X,Y) * f Y) / μ X
  let Q (j : ℕ) (X : Finset (Fin (n+1))) := 𝔼 Y ∈ rowOverlapSlice l j X, f Y
  let τ := ∑ z ∈ ((univ : Finset (Fin (n+1))).powersetCard k) ×ˢ
    ((univ : Finset (Fin (n+1))).powersetCard l), w z
  let κ := ∑ z ∈ overlapOrbit (n+1) k l 1, w z
  let B : ℝ := ((9/8 : ℝ) / (1-495/512)^2) / (bitDeviation a * bitDeviation b)
  have hp : 1 ≤ p := by norm_num [p]
  have hB : 0 ≤ B := by unfold B bitDeviation; positivity
  have hκ : ((n+1 : ℕ) : ℝ)/8 ≤ κ :=
    bit_thinning_dense_coefficient_lower hk₀ hl₀ a b ha hb (by linarith) (by linarith) hab
  have hκ' : 0 < κ := (by positivity : 0 < ((n+1 : ℕ) : ℝ)/8).trans_le hκ
  have hμ (X : Finset (Fin (n+1))) : 0 ≤ μ X := by
    unfold μ uniformRankWeight
    split_ifs <;> positivity
  have hD (g : Finset (Fin (n+1)) → ℝ) : weightedPNorm μ p (D g) ≤ B * weightedPNorm ν p g := by
    have he := bit_thinning_derivative_gain (m := n+1) (k := k) (l := l) ha₀ ha₁ hb₀ hb₁ hρ g
    change weightedPNorm μ p (D g) ≤ _ at he ⊢
    refine he.trans ?_
    change _ ≤ (B * weightedPNorm ν p g)
    rw [show B * weightedPNorm ν p g = ((9/8 : ℝ)/(1-495/512)^2) *
      (weightedPNorm ν p g / (bitDeviation a * bitDeviation b)) by unfold B; ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (norm_uniform_monotone_to_two hl (show 2 ≤ p by norm_num [p]) g)
      (by unfold bitDeviation; positivity)) (by positivity)
  have hτ : |τ| ≤ B := by
    have he := derivative_mass_eq_integral (k := k) (l := l) a b hk
    have h := uniform_rank_abs_mean (k := k) hp (D (fun _ => 1))
    change |∑ X, μ X * D (fun _ => 1) X| ≤ _ at h
    have hh : τ = ∑ X, μ X * D (fun _ => 1) X := by simpa [τ,D,w,μ,mul_one] using he
    rw [hh]
    refine h.trans ((hD (fun _ => 1)).trans_eq ?_)
    rw [show ν = uniformRankWeight (n+1) l from rfl, uniform_rank_norm_one hl, mul_one]
  have hQ : weightedPNorm μ p (Q 0) ≤ weightedPNorm ν p f := row_overlap_pnorm hp hk hl f
  have hfn : 0 ≤ weightedPNorm ν p f := Real.rpow_nonneg
    (sum_nonneg fun X _ => mul_nonneg
      (by unfold ν uniformRankWeight; split_ifs <;> positivity) (Real.rpow_nonneg (abs_nonneg _) _)) _
  have hidentity : weightedPNorm μ p (fun X => κ * (Q 1 X - Q 0 X)) =
      weightedPNorm μ p (fun X => D f X + (-τ) * Q 0 X) := by
    unfold weightedPNorm
    congr 1
    refine sum_congr rfl fun X _ => ?_
    by_cases hX : X.card = k
    · have he := bit_thinning_conditional_centered (l := l) (a := a) (b := b) hk f X hX
      change D f X = τ * Q 0 X + κ * (Q 1 X - Q 0 X) at he
      dsimp only
      rw [he,show τ * Q 0 X + κ * (Q 1 X - Q 0 X) + (-τ)*Q 0 X =
        κ*(Q 1 X - Q 0 X) by ring]
    · have hz : μ X = 0 := by simp [μ,uniformRankWeight,hX]
      simp [hz]
  have hmul : κ * weightedPNorm μ p (fun X => Q 1 X - Q 0 X) ≤ 2*B*weightedPNorm ν p f := by
    have hnorm := weighted_pnorm_smul μ hμ (show 0 < p by linarith) κ
      (fun X => Q 1 X - Q 0 X)
    rw [abs_of_pos hκ',hidentity] at hnorm
    rw [← hnorm]
    refine (weighted_pnorm_add μ hμ hp _ _).trans ?_
    rw [weighted_pnorm_smul μ hμ (show 0 < p by linarith),abs_neg]
    nlinarith only [hD f, mul_le_mul hτ hQ
      (Real.rpow_nonneg (sum_nonneg fun X _ => mul_nonneg (hμ X)
        (Real.rpow_nonneg (abs_nonneg _) _)) _) hB]
  change weightedPNorm μ p (fun X => Q 1 X-Q 0 X) ≤ 16*B/((n+1 : ℕ):ℝ)*weightedPNorm ν p f
  have hleft : 0 ≤ weightedPNorm μ p (fun X => Q 1 X-Q 0 X) :=
    Real.rpow_nonneg (sum_nonneg fun X _ => mul_nonneg (hμ X)
      (Real.rpow_nonneg (abs_nonneg _) _)) _
  have ht := (mul_le_mul_of_nonneg_right hκ hleft).trans hmul
  have ht' := (le_div_iff₀ (by positivity : 0 < ((n+1 : ℕ):ℝ)/8)).2
    (by simpa only [mul_comm (((n+1 : ℕ):ℝ)/8)] using ht)
  convert ht' using 1
  field_simp
  <;> ring

private theorem bit_deviation_lower {a : ℝ} (ha₀ : 1/16 ≤ a) (ha₁ : a ≤ 15/16) :
    1/5 ≤ bitDeviation a := by
  unfold bitDeviation
  have h : 0 ≤ a*(1-a) := mul_nonneg (by linarith) (by linarith)
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt h]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha₀) (sub_nonneg.mpr ha₁)]

theorem dense_bit_correlation_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : a+b ≤ 110/119) : |bitCorrelation a b 0| ≤ 55/64 := by
  have ha' : a < 1 := by linarith
  have hb' : b < 1 := by linarith
  have hα : 0 < bitDeviation a := by unfold bitDeviation; positivity
  have hβ : 0 < bitDeviation b := by unfold bitDeviation; positivity
  have hden : 0 < (1-a)*(1-b) := mul_pos (by linarith) (by linarith)
  have hab : 0 < a*b := mul_pos ha hb
  have he : |bitCorrelation a b 0|^2 = (a*b) / ((1-a)*(1-b)) := by
    rw [sq_abs]
    unfold bitCorrelation bitDeviation
    have hsa := Real.sq_sqrt (mul_nonneg ha.le (sub_nonneg.mpr ha'.le))
    have hsb := Real.sq_sqrt (mul_nonneg hb.le (sub_nonneg.mpr hb'.le))
    simp only [div_pow, mul_pow, hsa,hsb,zero_sub,neg_sq]
    field_simp [ha.ne',hb.ne',hden.ne']
    <;> ring
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num : (0:ℝ) ≤ 55/64)
  rw [he, div_le_iff₀ hden]
  have hsum : (a+b)^2 ≤ (110/119 : ℝ)^2 := pow_le_pow_left₀ (by positivity) hs 2
  nlinarith only [hs, hsum, sq_nonneg (a-b)]

/-- The dense population chosen in the proof of §2.9 satisfies the
required estimate with an absolute constant and exponent. -/
theorem overlap_canonical_population_gain {k l : ℕ} (hk : 1000 ≤ k) (hl : 1000 ≤ l)
    (hkl : k ≤ 6*l) (hlk : l ≤ 6*k)
    (D : ℕ) (hD : D = k+l+(k+l)/5) (f : Finset (Fin D) → ℝ) :
    weightedPNorm (uniformRankWeight D k) (256/127) (fun X =>
      (𝔼 Y ∈ rowOverlapSlice l 1 X, f Y) - (𝔼 Y ∈ rowOverlapSlice l 0 X, f Y)) ≤
      (1000000 / ((k : ℝ)+l)) * weightedPNorm (uniformRankWeight D l) (256/127) f := by
  let a : ℝ := (11/10)*(k : ℝ)/D
  let b : ℝ := (11/10)*(l : ℝ)/D
  have hDpos : 0 < D := by omega
  have hDR : 0 < (D : ℝ) := by exact_mod_cast hDpos
  have hS : (k : ℝ) + l ≤ D := by exact_mod_cast (by omega : k+l ≤ D)
  have hDlow : (119 : ℝ)*((k : ℝ)+l) ≤ 100*D := by
    exact_mod_cast (by omega : 119*(k+l) ≤ 100*D)
  have hDhigh : (5 : ℝ)*D ≤ 6*((k : ℝ)+l) := by
    exact_mod_cast (by omega : 5*D ≤ 6*(k+l))
  have hklR : (k : ℝ) ≤ 6*l := by exact_mod_cast hkl
  have hlkR : (l : ℝ) ≤ 6*k := by exact_mod_cast hlk
  have ha : 1/16 ≤ a := by unfold a; rw [le_div_iff₀ hDR]; linarith
  have hb : 1/16 ≤ b := by unfold b; rw [le_div_iff₀ hDR]; linarith
  have hab : a+b ≤ 110/119 := by
    unfold a b
    rw [← add_div,div_le_iff₀ hDR]
    linarith
  have ha' : a ≤ 15/16 := by linarith
  have hb' : b ≤ 15/16 := by linarith
  have hα := bit_deviation_lower ha ha'
  have hβ := bit_deviation_lower hb hb'
  have hαβ : (1/25 : ℝ) ≤ bitDeviation a * bitDeviation b := by
    have h := mul_le_mul hα hβ (by norm_num : (0:ℝ) ≤ 1/5) (by linarith)
    norm_num at h
    exact h
  have hρ := dense_bit_correlation_le (a := a) (b := b) (by linarith) (by linarith) hab
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hDpos.ne'
  have h := dense_overlap_pnorm_gain hk hl (by omega) (by omega) a b
    (by unfold a; push_cast; field_simp) (by unfold b; push_cast; field_simp)
    ha ha' hb hb' (by linarith) hρ f
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg
    (sum_nonneg fun X _ => mul_nonneg (by unfold uniformRankWeight; split_ifs <;> positivity)
      (Real.rpow_nonneg (abs_nonneg _) _)) _))
  have hC : 16 * ((9 / 8 : ℝ) / (1-495/512)^2 / (bitDeviation a * bitDeviation b)) ≤ 1000000 := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < bitDeviation a * bitDeviation b)]
    norm_num at *
    linarith
  exact (div_le_div_of_nonneg_right hC hDR.le).trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) hS)

end WindowSlices
