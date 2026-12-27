module

/- the test field `D R_{εl} g` on a cube. informal-proof.md section 6, i-iii. -/
public import Kato.Carleson.Measure
public import Kato.Carleson.Test

@[expose] public section

open MeasureTheory TauCeti
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace Kato.R5

variable {n : ℕ}

theorem setIntegral_sq_le {F : Type*} [NormedAddCommGroup F] (f : Lp F 2 (volume : Measure (E n)))
    (s : Set (E n)) : ∫ x in s, ‖f x‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  rw [norm_sq_integral]
  exact setIntegral_le_integral ((Lp.memLp f).integrable_norm_pow two_ne_zero)
    (.of_forall fun x => by positivity)

theorem real_cube (k : ℤ) (m : Fin n → ℤ) : volume.real (cube k m) = ((2 : ℝ) ^ k) ^ n := by
  rw [Measure.real, volume_cube, ENNReal.toReal_ofReal (by positivity)]

/-- The cube lemma with `L²(ℝⁿ)` norms on the right. -/
theorem cube_lemma' (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : H1g n) (k : ℤ) (m : Fin n → ℤ) (r X : ℝ),
    0 ≤ r → r ≤ 1 → 0 ≤ X → ‖(sys n).j u‖ ≤ r * 2 ^ k * X → ‖(sys n).D u‖ ≤ X →
    ‖∫ x in cube k m, (sys n).D u x‖ ^ 2 ≤ C * r * ((2 : ℝ) ^ k) ^ n * X ^ 2 := by
  obtain ⟨C, hC⟩ := cube_lemma n
  refine ⟨2 * C, by positivity, fun u k m r X hr hr1 hX h1 h2 => (hC u k m).trans ?_⟩
  have l0 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  set l : ℝ := 2 ^ k
  have e1 : ∫ x in cube k m, ‖(sys n).j u x‖ ^ 2 ≤ (r * l * X) ^ 2 :=
    (setIntegral_sq_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) h1 2)
  have e2 : √(∫ x in cube k m, ‖(sys n).j u x‖ ^ 2) ≤ r * l * X :=
    Real.sqrt_le_iff.2 ⟨by positivity, e1⟩
  have e3 : √(∫ x in cube k m, ‖(sys n).D u x‖ ^ 2) ≤ X :=
    Real.sqrt_le_iff.2 ⟨hX, (setIntegral_sq_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) h2 2)⟩
  calc _ ≤ C * l ^ ((n : ℤ) - 1) * (r * l * X) * X + C * l ^ ((n : ℤ) - 2) * (r * l * X) ^ 2 := by
        gcongr
    _ = C * r * l ^ n * X ^ 2 + C * r ^ 2 * l ^ n * X ^ 2 := by
        rw [zpow_sub₀ l0.ne', zpow_sub₀ l0.ne', zpow_natCast, zpow_one,
          show l ^ (2 : ℤ) = l ^ 2 from by norm_cast]
        field_simp
    _ ≤ C * r * l ^ n * X ^ 2 + C * r * l ^ n * X ^ 2 := by
        gcongr
        nlinarith
    _ = _ := by ring

theorem geom (k : ℤ) (c : ℝ) (hc : 0 ≤ c) (φ : ℤ → ℝ≥0∞) (h0 : ∀ j, ¬j ≤ k → φ j = 0)
    (h : ∀ j, j ≤ k → φ j ≤ ENNReal.ofReal (c * ((2 : ℝ) ^ j / 2 ^ k) ^ 2)) :
    ∑' j, φ j ≤ ENNReal.ofReal (2 * c) := by
  have hi : Function.Injective fun i : ℕ => k - (i : ℤ) := fun a b hab => by
    simp only at hab; omega
  rw [← hi.tsum_eq (f := φ) fun j hj => by
    by_cases hjk : j ≤ k
    · exact ⟨(k - j).toNat, by simp only; omega⟩
    · exact absurd (h0 j hjk) hj]
  have hs := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left c
  calc _ ≤ ∑' i : ℕ, ENNReal.ofReal (c * (1 / 4) ^ i) := by
        refine tsum_le_tsum fun i => (h _ (by omega)).trans (le_of_eq ?_)
        rw [zpow_sub₀ two_ne_zero, zpow_natCast]
        congr 2
        have : (2 : ℝ) ^ k ≠ 0 := by positivity
        rw [div_div_cancel_left₀ this, inv_pow, ← pow_mul, mul_comm, pow_mul, one_div, inv_pow]
        norm_num
    _ = ENNReal.ofReal (∑' i : ℕ, c * (1 / 4) ^ i) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hs.summable).symm
    _ ≤ _ := by
        rw [hs.tsum_eq]
        refine ENNReal.ofReal_le_ofReal ?_
        norm_num
        linarith

theorem sq_two (a b : ℂ) : ‖b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖a - b‖ₑ ^ 2 := by
  have h : ‖b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖a - b‖ ^ 2 := by
    have h1 : ‖b‖ ≤ ‖a‖ + ‖a - b‖ := by
      have := norm_sub_le a (a - b); rwa [sub_sub_cancel] at this
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖a‖ - ‖a - b‖)]
  have h3 := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (by norm_num)] at h3
  simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.ofReal_ofNat] using h3

/-- Test fields exist on all cubes, with uniform constants. -/
theorem exists_isTest (n : ℕ) {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam) (Cp : ℝ≥0) :
    ∃ M : ℝ, 0 < M ∧ ∃ Cs : ℝ≥0, ∀ (a : Coeff (L2V n) lam Lam)
      (γ : ℤ → E n → EuclideanSpace ℂ (Fin n)), (∀ k, Measurable (γ k)) →
      (∀ x : H1g n, ∑' k : ℤ, ∫⁻ y,
        ‖(sys n).theta a (2 ^ k) ((sys n).D x) y - ⟪γ k y, avg k ((sys n).D x) y⟫_ℂ‖ₑ ^ 2 ≤
        Cp * ‖(sys n).D x‖ₑ ^ 2) →
      ∀ k m w, ‖w‖ = 1 → ∃ F, IsTest γ M Cs k m w F := by
  obtain ⟨C1, hC1, htest⟩ := exists_test n
  obtain ⟨C2, hC2, hcube⟩ := cube_lemma' n
  have hLam : 0 < Lam := hlam.trans_le hle
  have hs : 0 < √lam := Real.sqrt_pos.2 hlam
  set K1 := Lam / √lam
  set K2 := Lam / lam
  have hK1 : 0 < K1 := by positivity
  have hK2 : 0 < K2 := by positivity
  set K := 1 + K1 + K2 with hK
  -- `ε` with `K ε ≤ 1` and `C₂ (K ε) K² C₁ ≤ 1/64`
  set ε := (K * (1 + 64 * C2 * K ^ 2 * C1))⁻¹ with hε
  have ε0 : 0 < ε := by positivity
  have hKε : K * ε = (1 + 64 * C2 * K ^ 2 * C1)⁻¹ := by
    rw [hε, mul_inv, mul_inv_cancel_left₀ (by positivity)]
  have hKε1 : K * ε ≤ 1 := by
    rw [hKε]; exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have hsmall : C2 * (K * ε) * K ^ 2 * C1 ≤ 1 / 64 := by
    rw [hKε, mul_right_comm C2, mul_right_comm (C2 * K ^ 2), ← div_eq_mul_inv,
      div_le_iff₀ (by positivity)]
    linarith
  set M := K ^ 2 * C1 with hM
  have M0 : 0 < M := by positivity
  set c := (K1 * ε⁻¹) ^ 2 * C1 with hc
  have c0 : 0 ≤ c := by positivity
  refine ⟨M, M0, 2 * (2 * c).toNNReal + 2 * (Cp * M.toNNReal), fun a γ hγ hPP k m w hw => ?_⟩
  obtain ⟨g, hg1, hg2⟩ := htest k m w hw
  have l0 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  set l : ℝ := 2 ^ k with hl
  have t0 : 0 < ε * l := by positivity
  set f := (sys n).resV a (ε * l) ((sys n).j g) with hf
  set u := f - g with hu
  set X := ‖(sys n).D g‖ with hX
  have X0 : 0 ≤ X := norm_nonneg _
  obtain ⟨b1, b2⟩ := (sys n).norm_res_sub_le a t0 g
  have b1' : ‖(sys n).j u‖ ≤ K1 * (ε * l) * X := by rw [hu, map_sub]; exact b1
  have b2' : ‖(sys n).D u‖ ≤ K2 * X := b2
  have hfu : (sys n).D f = (sys n).D g + (sys n).D u := by rw [hu, map_sub]; abel
  have hDf : ‖(sys n).D f‖ ≤ K * X := by
    rw [hfu]
    refine (norm_add_le _ _).trans ?_
    rw [hK]; nlinarith
  have hDf2 : ‖(sys n).D f‖ ^ 2 ≤ M * l ^ n := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hDf 2).trans ?_
    rw [mul_pow, hM, mul_assoc]
    gcongr
  have V0 : (0 : ℝ) < l ^ n := by positivity
  have hfin : IsFiniteMeasure (volume.restrict (cube k m)) :=
    isFiniteMeasure_restrict.2 (volume_cube_ne_top k m)
  refine ⟨(sys n).D f, ?_, ?_, ?_⟩
  · rw [real_cube]
    exact (setIntegral_sq_le _ _).trans hDf2
  · have hint (G : L2V n) : Integrable G (volume.restrict (cube k m)) :=
      ((Lp.memLp G).restrict _).integrable one_le_two
    have i1 : ∫ x in cube k m, (sys n).D f x =
        l ^ n • w + ∫ x in cube k m, (sys n).D u x := by
      rw [hfu, integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add _ _))]
      refine (integral_add (hint _) (hint _)).trans ?_
      congr 1
      rw [setIntegral_congr_ae (g := fun _ => w) (measurableSet_cube k m) hg1, setIntegral_const,
        real_cube]
    have i2 := hcube u k m (K * ε) (K * X) (by positivity) hKε1 (by positivity)
      (b1'.trans (by
        have : K1 ≤ K * K := by nlinarith
        calc K1 * (ε * l) * X ≤ K * K * (ε * l) * X := by gcongr
          _ = _ := by ring))
      (b2'.trans (by gcongr; linarith))
    have i3 : ‖∫ x in cube k m, (sys n).D u x‖ ≤ 1 / 8 * l ^ n := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (i2.trans ?_)
      calc C2 * (K * ε) * l ^ n * (K * X) ^ 2 = C2 * (K * ε) * K ^ 2 * l ^ n * X ^ 2 := by ring
        _ ≤ C2 * (K * ε) * K ^ 2 * l ^ n * (C1 * l ^ n) := by gcongr
        _ = (C2 * (K * ε) * K ^ 2 * C1) * (l ^ n) ^ 2 := by ring
        _ ≤ 1 / 64 * (l ^ n) ^ 2 := by gcongr
        _ = _ := by ring
    have i4 : ⨍ x in cube k m, (sys n).D f x =
        w + (l ^ n)⁻¹ • ∫ x in cube k m, (sys n).D u x := by
      rw [setAverage_eq, real_cube, i1, smul_add, inv_smul_smul₀ V0.ne']
    have i5 : ‖(l ^ n)⁻¹ • ∫ x in cube k m, (sys n).D u x‖ ≤ 1 / 8 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ V0]
      linarith
    have i6 := (abs_le.1 ((Complex.abs_re_le_norm _).trans
      (norm_inner_le_norm (𝕜 := ℂ) w ((l ^ n)⁻¹ • ∫ x in cube k m, (sys n).D u x)))).1
    rw [i4, inner_add_right, Complex.add_re, FormSys.re_self, hw]
    rw [hw] at i6
    linarith
  · -- `Θ_{2ʲ} D f` is small at scales `2ʲ ≤ l`
    set y := (((ε * l : ℝ) : ℂ) ^ 2)⁻¹ • ((sys n).j g - (sys n).res a (ε * l) ((sys n).j g)) with hy
    have g1 : ((sys n).j f, y) ∈ ((sys n).op a).graph := (sys n).res_mem_graph a t0 _
    have g2 : ‖y‖ ≤ K1 * (ε * l)⁻¹ * X := by
      rw [hy, norm_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg t0.le,
        norm_sub_rev]
      refine (mul_le_mul_of_nonneg_left (b1 : _ ≤ K1 * (ε * l) * X) (by positivity)).trans (le_of_eq ?_)
      have hT : ε * l ≠ 0 := t0.ne'
      generalize ε * l = T at hT
      linear_combination (K1 * X * T⁻¹) * inv_mul_cancel₀ hT
    have g3 (j : ℤ) : ‖(sys n).theta a (2 ^ j) ((sys n).D f)‖ₑ ^ 2 ≤
        ENNReal.ofReal ((c * l ^ n) * ((2 : ℝ) ^ j / 2 ^ k) ^ 2) := by
      have j0 : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [(sys n).theta_D_of_mem_graph a j0 g1, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg j0.le]
      have := ((sys n).norm_res_le a j0 y).trans g2
      calc _ ≤ (2 ^ j * (K1 * (ε * l)⁻¹ * X)) ^ 2 := by gcongr
        _ = (K1 * ε⁻¹) ^ 2 * (2 ^ j / l) ^ 2 * X ^ 2 := by
            rw [mul_inv]; ring
        _ ≤ (K1 * ε⁻¹) ^ 2 * (2 ^ j / l) ^ 2 * (C1 * l ^ n) := by gcongr
        _ = _ := by rw [hc]; ring
    set A : ℤ → ℝ≥0∞ := fun j => if j ≤ k then ‖(sys n).theta a (2 ^ j) ((sys n).D f)‖ₑ ^ 2 else 0
    have hA : ∑' j, A j ≤ ENNReal.ofReal (2 * (c * l ^ n)) :=
      geom k _ (by positivity) A (fun j hj => ite_eq_right hj) fun j hj => by
        simp only [A, ite_eq_left hj]; exact g3 j
    set B : ℤ → ℝ≥0∞ := fun j => ∫⁻ y, ‖(sys n).theta a (2 ^ j) ((sys n).D f) y -
      ⟪γ j y, avg j ((sys n).D f) y⟫_ℂ‖ₑ ^ 2
    have hterm (j : ℤ) : ∫⁻ x in slice k m j, ‖⟪γ j x, avg j ((sys n).D f) x⟫_ℂ‖ₑ ^ 2 ≤
        2 * A j + 2 * B j := by
      by_cases hj : j ≤ k
      · refine (setLIntegral_le_lintegral _ _).trans ?_
        have m1 := (Lp.stronglyMeasurable ((sys n).theta a (2 ^ j) ((sys n).D f))).measurable
        simp only [A, B, ite_eq_left hj]
        rw [enorm_sq_eq, ← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp),
          ← lintegral_add_left ((m1.eNorm.pow_const 2).const_mul 2)]
        exact lintegral_mono fun x => sq_two _ _
      · rw [slice_of_not_le hj]; simp
    have hv : volume (cube k m) = ENNReal.ofReal (l ^ n) := volume_cube k m
    calc _ ≤ ∑' j, (2 * A j + 2 * B j) := tsum_le_tsum hterm
      _ = 2 * ∑' j, A j + 2 * ∑' j, B j := by
          rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ 2 * ENNReal.ofReal (2 * (c * l ^ n)) + 2 * (Cp * ENNReal.ofReal (M * l ^ n)) := by
          gcongr
          refine (hPP f).trans ?_
          gcongr
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal hDf2
      _ = _ := by
          rw [hv, ← mul_assoc 2 c, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul M0.le]
          push_cast
          rw [ENNReal.ofReal, ENNReal.ofReal, ENNReal.ofReal]
          ring

end Kato.R5
