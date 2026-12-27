module

/- Principal part approximation. informal-proof.md section 5. -/
public import Kato.Principal.Gamma
public import Kato.Principal.Osc

@[expose] public section

open MeasureTheory TauCeti
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace Kato

variable {n : ℕ}

theorem avg_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℤ} {m : Fin n → ℤ}
    {x : E n} (hx : x ∈ cube k m) (f : E n → F) : avg k f x = ⨍ y in cube k m, f y := by
  rw [avg, mem_cube.1 hx]

/-- `γ_k` for `Θ_k`. -/
def gamma {lam Lam : ℝ} (a : Coeff (L2V n) lam Lam) (k : ℤ) : E n → EuclideanSpace ℂ (Fin n) :=
  gam k ((sys n).theta a (2 ^ k))

/-- Comparison of `T v` with `γ · A_k v`, summed over the cubes. -/
theorem gam_compare_total {K : ℝ≥0} {k : ℤ} {T : L2V n →L[ℂ] L2 n} (hT : CubeOff K k T)
    (v : L2V n) (w : Fin n → H1g n) (hw : ∀ i, comp i v = (sys n).j (w i)) :
    ∫⁻ x, ‖T v x - ⟪gam k T x, avg k v x⟫_ℂ‖ₑ ^ 2 ≤
      S0 n * K * (2 ^ n * n) * S0 n * (ENNReal.ofReal ((2 ^ k) ^ 2) * gradSq w) := by
  set X := ENNReal.ofReal ((2 ^ k) ^ 2) * gradSq w
  rw [lintegral_cubes k]
  calc _ ≤ ∑' m : Fin n → ℤ, S0 n * (K * ∑' p : Fin n → ℤ, (wt (2 * n + 2) p)⁻¹ *
          ∫⁻ y in cube k (m + p), ‖v y - ⨍ x in cube k m, v x‖ₑ ^ 2) := by
        refine tsum_le_tsum fun m => ?_
        refine le_trans (le_of_eq ?_) (gam_compare hT m v (⨍ x in cube k m, v x))
        exact setLIntegral_congr_fun (measurableSet_cube k m) fun x hx => by rw [avg_eq hx]
    _ = S0 n * (K * ∑' p : Fin n → ℤ, (wt (2 * n + 2) p)⁻¹ * ∑' m : Fin n → ℤ,
          ∫⁻ y in cube k (m + p), ‖v y - ⨍ x in cube k m, v x‖ₑ ^ 2) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, tsum_comm]
        simp only [ENNReal.tsum_mul_left]
    _ ≤ S0 n * (K * ∑' p : Fin n → ℤ, (2 ^ n * n * X) * (wt (2 * n) p)⁻¹) := by
        refine mul_le_mul_right (mul_le_mul_right (tsum_le_tsum fun p => ?_) _) _
        calc _ ≤ (wt (2 * n + 2) p)⁻¹ * (2 ^ n * n * wt 2 p * X) := by
              gcongr; exact osc k p v w hw
          _ = (2 ^ n * n * X) * (wt 2 p * (wt (2 + 2 * n) p)⁻¹) := by
              rw [add_comm 2 (2 * n)]; ring
          _ = _ := by rw [wt_mul_inv]
    _ = _ := by rw [ENNReal.tsum_mul_left]; change S0 n * (K * (_ * S0 n)) = _; ring

/-- All properties of `gamma` at once, with one constant. -/
theorem gamma_main (n : ℕ) {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam) : ∃ C : ℝ≥0,
    ∀ a : Coeff (L2V n) lam Lam, IsMult a → ∀ k : ℤ,
      (∀ m, ∫⁻ x in cube k m, ‖gamma a k x‖ₑ ^ 2 ≤ C * volume (cube k m)) ∧
      ∀ (v : L2V n) (w : Fin n → H1g n), (∀ i, comp i v = (sys n).j (w i)) →
        ∫⁻ x, ‖(sys n).theta a (2 ^ k) v x - ⟪gamma a k x, avg k v x⟫_ℂ‖ₑ ^ 2 ≤
          C * (ENNReal.ofReal ((2 ^ k) ^ 2) * gradSq w) := by
  obtain ⟨K, hK⟩ := exists_cubeOff n hlam hle
  have h1 : (n : ℝ≥0∞) * (S0 n * (K * S0 n)) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (ENNReal.mul_ne_top (S0_ne_top n)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (S0_ne_top n)))
  have h2 : S0 n * K * (2 ^ n * n) * S0 n ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (S0_ne_top n) ENNReal.coe_ne_top)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) (ENNReal.natCast_ne_top n))) (S0_ne_top n)
  lift (n : ℝ≥0∞) * (S0 n * (K * S0 n)) to ℝ≥0 using h1 with C1 hC1
  lift S0 n * K * (2 ^ n * n) * S0 n to ℝ≥0 using h2 with C2 hC2
  refine ⟨C1 + C2, fun a ha k => ⟨fun m => ?_, fun v w hw => ?_⟩⟩
  · refine (gam_local (hK a ha k) m).trans ?_
    rw [← hC1, ENNReal.coe_add]
    gcongr
    exact le_self_add
  · refine (gam_compare_total (hK a ha k) v w hw).trans ?_
    rw [← hC2, ENNReal.coe_add]
    gcongr
    exact le_add_self

theorem ofReal_gradSq (r : ℝ) (hr : 0 ≤ r) (w : Fin n → H1g n) :
    ENNReal.ofReal (r * ∑ i, ‖(sys n).D (w i)‖ ^ 2) = ENNReal.ofReal r * gradSq w := by
  rw [ENNReal.ofReal_mul hr, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, gradSq]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem enorm_sq_comp (F : L2V n) : ‖F‖ₑ ^ 2 = ∑ i, ‖comp i F‖ₑ ^ 2 := by
  have h : ∀ᵐ x, ‖F x‖ₑ ^ 2 = ∑ i, ‖comp i F x‖ₑ ^ 2 := by
    filter_upwards [ae_all_iff.2 fun i => comp_apply_ae i F] with x hx
    rw [PiLp.eNorm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ => by rw [hx i]
  rw [enorm_sq_eq, lintegral_congr_ae h, lintegral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => (enorm_sq_eq _).symm
  · exact fun i _ => (Lp.stronglyMeasurable (comp i F)).measurable.eNorm.pow_const 2

/-- The pilot sum for `gamma`, from the comparison property at each scale. -/
theorem pilot_sum {C : ℝ≥0} (Φ : ℤ → L2V n → ℝ≥0∞)
    (hΦ : ∀ k (v : L2V n) (w : Fin n → H1g n), (∀ i, comp i v = (sys n).j (w i)) →
      Φ k v ≤ C * (ENNReal.ofReal ((2 ^ k) ^ 2) * gradSq w)) (x : H1g n) :
    ∑' k : ℤ, Φ k ((sys n).D (P n (2 ^ k) ((sys n).j x))) ≤
      (C * 4 : ℝ≥0) * ‖(sys n).D x‖ₑ ^ 2 := by
  have h (k : ℤ) : Φ k ((sys n).D (P n (2 ^ k) ((sys n).j x))) ≤ C * ∑ i,
      ‖(((2 : ℝ) ^ k : ℝ) : ℂ) • (sys n).D ((sys n).resV (Coeff.one (L2V n)) (2 ^ k)
        (comp i ((sys n).D x)))‖ₑ ^ 2 := by
    refine (hΦ k _ (fun i => P n (2 ^ k) (comp i ((sys n).D x)))
      fun i => comp_D_P (zpow_pos two_pos k) x i).trans (le_of_eq ?_)
    rw [gradSq, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eNorm_smul, mul_pow]
    congr 1
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ENNReal.ofReal_pow (by positivity)]
  refine (tsum_le_tsum h).trans ?_
  rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ENNReal.coe_mul,
    mul_assoc, enorm_sq_comp ((sys n).D x)]
  refine mul_le_mul_right ?_ (C : ℝ≥0∞)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (sys n).lap_sq_grad (comp i ((sys n).D x))

/-- 5ii: existence of `γ_k`, its local bound, and the comparison on `(H¹)ⁿ`. -/
theorem exists_gamma (n : ℕ) {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam) : ∃ C : ℝ≥0,
    ∀ a : Coeff (L2V n) lam Lam, IsMult a → ∃ γ : ℤ → E n → EuclideanSpace ℂ (Fin n),
      (∀ k, Measurable (γ k)) ∧
      (∀ k m, ∫⁻ x in cube k m, ‖γ k x‖ₑ ^ 2 ≤ C * volume (cube k m)) ∧
      ∀ (k : ℤ) (v : L2V n) (w : Fin n → H1g n), (∀ i, comp i v = (sys n).j (w i)) →
        ∫⁻ x, ‖(sys n).theta a (2 ^ k) v x - ⟪γ k x, avg k v x⟫_ℂ‖ₑ ^ 2 ≤
          C * ENNReal.ofReal (((2 : ℝ) ^ k) ^ 2 * ∑ i, ‖(sys n).D (w i)‖ ^ 2) := by
  obtain ⟨C, hC⟩ := gamma_main n hlam hle
  refine ⟨C, fun a ha => ⟨gamma a, fun k => measurable_gam k _, fun k => (hC a ha k).1,
    fun k v w hw => ?_⟩⟩
  rw [ofReal_gradSq _ (by positivity)]
  exact (hC a ha k).2 v w hw

/-- **Pilot**, dyadic form: `Σ_k ‖Θ_k ∇P_k x - γ_k · A_k ∇P_k x‖² ≤ C ‖∇x‖²`, stated for every
`γ` with the comparison property of `exists_gamma`. -/
theorem pilot (n : ℕ) {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam) : ∃ C : ℝ≥0,
    ∀ a : Coeff (L2V n) lam Lam, IsMult a → ∃ γ : ℤ → E n → EuclideanSpace ℂ (Fin n),
      (∀ k, Measurable (γ k)) ∧
      (∀ k m, ∫⁻ x in cube k m, ‖γ k x‖ₑ ^ 2 ≤ C * volume (cube k m)) ∧
      ∀ x : H1g n, ∑' k : ℤ, ∫⁻ y,
        ‖(sys n).theta a (2 ^ k) ((sys n).D (P n (2 ^ k) ((sys n).j x))) y -
          ⟪γ k y, avg k ((sys n).D (P n (2 ^ k) ((sys n).j x))) y⟫_ℂ‖ₑ ^ 2 ≤
        C * ‖(sys n).D x‖ₑ ^ 2 := by
  obtain ⟨C, hC⟩ := gamma_main n hlam hle
  refine ⟨C * 4, fun a ha => ⟨gamma a, fun k => measurable_gam k _, fun k m => ?_, fun x => ?_⟩⟩
  · refine ((hC a ha k).1 m).trans ?_
    gcongr
    exact le_mul_of_one_le_right zero_le (by norm_num)
  · exact pilot_sum (fun k v => ∫⁻ y, ‖(sys n).theta a (2 ^ k) v y -
      ⟪gamma a k y, avg k v y⟫_ℂ‖ₑ ^ 2) (fun k => (hC a ha k).2) x

theorem measurable_avg (k : ℤ) (f : E n → EuclideanSpace ℂ (Fin n)) : Measurable (avg k f) :=
  (measurable_of_countable fun m : Fin n → ℤ => ⨍ y in cube k m, f y).comp
    ((measurable_dyadicIndex k).comp (WithLp.measurable_ofLp 2 _))

/-- `γ · A_k f` is controlled by `A_k f`. -/
theorem inner_avg_le {C : ℝ≥0} {k : ℤ} {g : E n → EuclideanSpace ℂ (Fin n)}
    (hg : Measurable g) (hC : ∀ m, ∫⁻ x in cube k m, ‖g x‖ₑ ^ 2 ≤ C * volume (cube k m))
    (f : E n → EuclideanSpace ℂ (Fin n)) :
    ∫⁻ y, ‖⟪g y, avg k f y⟫_ℂ‖ₑ ^ 2 ≤ C * ∫⁻ y, ‖avg k f y‖ₑ ^ 2 := by
  rw [lintegral_cubes k, lintegral_cubes k fun y => ‖avg k f y‖ₑ ^ 2, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun m => ?_
  set c := ⨍ y in cube k m, f y
  calc _ ≤ ∫⁻ y in cube k m, ‖g y‖ₑ ^ 2 * ‖c‖ₑ ^ 2 := by
        refine setLIntegral_mono' (measurableSet_cube k m) fun y hy => ?_
        rw [avg_eq hy, ← mul_pow]
        exact pow_le_pow_left (eNorm_inner_le_eNorm (𝕜 := ℂ) _ _) 2
    _ ≤ C * volume (cube k m) * ‖c‖ₑ ^ 2 := by
        rw [lintegral_mul_const _ (hg.eNorm.pow_const 2)]
        gcongr
        exact hC m
    _ = C * ∫⁻ y in cube k m, ‖c‖ₑ ^ 2 := by rw [setLIntegral_const]; ring
    _ = _ := by
        congr 1
        exact setLIntegral_congr_fun (measurableSet_cube k m) fun y hy => by
          rw [avg_eq hy]

theorem avg_add (k : ℤ) (u v : L2V n) (y : E n) :
    avg k (u + v : L2V n) y = avg k u y + avg k v y := by
  have h (f : L2V n) := ((Lp.memLp f).restrict (cube k (dyadicIndex k y.ofLp)))
  have : IsFiniteMeasure (volume.restrict (cube k (dyadicIndex k y.ofLp))) :=
    isFiniteMeasure_restrict.2 (volume_cube_ne_top k _)
  simp only [avg, setAverage_eq]
  rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add u v)), ← smul_add]
  congr 1
  exact integral_add ((h u).integrable one_le_two) ((h v).integrable one_le_two)

theorem sq_three (a b c : ℂ) : ‖a + b - c‖ₑ ^ 2 ≤ 9 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2 + ‖c‖ₑ ^ 2) := by
  have h : ‖a + b - c‖ ^ 2 ≤ 9 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
    have h1 := (norm_sub_le (a + b) c).trans (add_le_add_left (norm_add_le a b) _)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖),
      sq_nonneg ‖a‖, sq_nonneg ‖b‖, sq_nonneg ‖c‖]
  have h3 := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)] at h3
  simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.ofReal_ofNat] using h3

/-- First term: `Σ_k ‖Θ_k D (x - P_k x)‖² ≤ C ‖D x‖²`. -/
theorem theta_sub {lam Lam : ℝ} (a : Coeff (L2V n) lam Lam) (x : H1g n) :
    ∑' k : ℤ, ‖(sys n).theta a (2 ^ k) ((sys n).D (x - P n (2 ^ k) ((sys n).j x)))‖ₑ ^ 2 ≤
      16 * ‖(sys n).D x‖ₑ ^ 2 := by
  have h (k : ℤ) : ‖(sys n).theta a (2 ^ k) ((sys n).D (x - P n (2 ^ k) ((sys n).j x)))‖ₑ ^ 2 ≤
      4 * ‖(((2 : ℝ) ^ (-k) : ℝ) : ℂ) •
        ((sys n).j x - (sys n).res (Coeff.one (L2V n)) (2 ^ k) ((sys n).j x))‖ₑ ^ 2 := by
    have h2 : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
    set z := x - P n (2 ^ k) ((sys n).j x) with hz
    have e : (sys n).j x - (sys n).res (Coeff.one (L2V n)) (2 ^ k) ((sys n).j x) =
        (sys n).j z := by rw [hz, map_sub]; rfl
    rw [e]
    have h3 := (sys n).smul_theta_D a h2 z
    have h4 := (sys n).norm_res_le a h2 ((sys n).j z)
    have h5 := (norm_sub_le ((sys n).j z) ((sys n).res a (2 ^ k) ((sys n).j z))).trans
      (add_le_add_right h4 _)
    rw [← h3, norm_smul, Complex.norm_real, Real.norm_of_nonneg h2.le] at h5
    have h6 : ‖(sys n).theta a (2 ^ k) ((sys n).D z)‖ ≤
        2 * ‖(((2 : ℝ) ^ (-k) : ℝ) : ℂ) • (sys n).j z‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), zpow_neg,
        ← mul_assoc, mul_comm (2 : ℝ), mul_assoc, le_inv_mul_iff₀ h2]
      linarith
    have h7 := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h6 2)
    rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm] at h7
    refine h7.trans (le_of_eq ?_)
    norm_num
  refine (tsum_le_tsum h).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right ((sys n).lap_sq_sub x) 4).trans (le_of_eq ?_)
  rw [← mul_assoc]; norm_num

/-- (PP) for the explicit `gamma`, together with its local bound. -/
theorem principal_part_gamma (n : ℕ) {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam) :
    ∃ C : ℝ≥0, ∀ a : Coeff (L2V n) lam Lam, IsMult a →
      (∀ k, Measurable (gamma a k)) ∧
      (∀ k m, ∫⁻ x in cube k m, ‖gamma a k x‖ₑ ^ 2 ≤ C * volume (cube k m)) ∧
      ∀ x : H1g n, ∑' k : ℤ, ∫⁻ y,
        ‖(sys n).theta a (2 ^ k) ((sys n).D x) y - ⟪gamma a k y, avg k ((sys n).D x) y⟫_ℂ‖ₑ ^ 2 ≤
        C * ‖(sys n).D x‖ₑ ^ 2 := by
  obtain ⟨C, hC⟩ := gamma_main n hlam hle
  obtain ⟨C', hC'⟩ := avg_sub_smooth n
  refine ⟨C + 9 * (16 + C * 4 + C * C'), fun a ha => ⟨fun k => measurable_gam k _, fun k m => ?_,
    fun x => ?_⟩⟩
  · refine ((hC a ha k).1 m).trans ?_
    rw [ENNReal.coe_add]
    gcongr
    exact le_self_add
  set X := ‖(sys n).D x‖ₑ ^ 2
  let u (k : ℤ) : L2V n := (sys n).D (x - P n (2 ^ k) ((sys n).j x))
  let v (k : ℤ) : L2V n := (sys n).D (P n (2 ^ k) ((sys n).j x))
  have huv (k : ℤ) : (sys n).D x = u k + v k := by simp only [u, v, map_sub, sub_add_cancel]
  let A (k : ℤ) := ∫⁻ y, ‖(sys n).theta a (2 ^ k) (u k) y‖ₑ ^ 2
  let B (k : ℤ) := ∫⁻ y, ‖(sys n).theta a (2 ^ k) (v k) y - ⟪gamma a k y, avg k (v k) y⟫_ℂ‖ₑ ^ 2
  let G (k : ℤ) := ∫⁻ y, ‖⟪gamma a k y, avg k (u k) y⟫_ℂ‖ₑ ^ 2
  have hsplit (k : ℤ) : ∫⁻ y, ‖(sys n).theta a (2 ^ k) ((sys n).D x) y -
      ⟪gamma a k y, avg k ((sys n).D x) y⟫_ℂ‖ₑ ^ 2 ≤ 9 * (A k + B k + G k) := by
    have mg : Measurable (gamma a k) := measurable_gam k _
    have m1 (f : L2V n) := (Lp.stronglyMeasurable ((sys n).theta a (2 ^ k) f)).measurable
    have m2 (f : L2V n) : Measurable fun y => ⟪gamma a k y, avg k f y⟫_ℂ :=
      continuous_inner.measurable.comp (mg.prodMk (measurable_avg k f))
    have mA := (m1 (u k)).eNorm.pow_const 2
    have mB : Measurable fun y => ‖(sys n).theta a (2 ^ k) (v k) y -
        ⟪gamma a k y, avg k (v k) y⟫_ℂ‖ₑ ^ 2 := ((m1 (v k)).sub (m2 (v k))).eNorm.pow_const 2
    simp only [A, B, G]
    rw [← lintegral_add_left mA, ← lintegral_add_left (by exact mA.add mB),
      ← lintegral_const_mul' _ _ (by norm_num)]
    refine lintegral_mono_ae ?_
    have e := huv k
    filter_upwards [Lp.coeFn_add ((sys n).theta a (2 ^ k) (u k)) ((sys n).theta a (2 ^ k) (v k))]
      with y hy
    rw [e, map_add, hy, Pi.add_apply, avg_add, inner_add_right]
    refine le_trans (le_of_eq ?_) (sq_three _ _ _)
    congr 2
    ring
  have hA : ∑' k, A k ≤ 16 * X := by
    simp only [A, ← enorm_sq_eq]
    exact theta_sub a x
  have hB : ∑' k, B k ≤ (C * 4 : ℝ≥0) * X :=
    pilot_sum (fun k v => ∫⁻ y, ‖(sys n).theta a (2 ^ k) v y -
      ⟪gamma a k y, avg k v y⟫_ℂ‖ₑ ^ 2) (fun k => (hC a ha k).2) x
  have hG : ∑' k, G k ≤ C * (C' * X) := by
    refine (tsum_le_tsum fun k => inner_avg_le (measurable_gam k _) (hC a ha k).1 (u k)).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right (hC' x) _
  calc _ ≤ ∑' k, 9 * (A k + B k + G k) := tsum_le_tsum hsplit
    _ = 9 * (∑' k, A k + ∑' k, B k + ∑' k, G k) := by
        rw [ENNReal.tsum_mul_left, tsum_add, tsum_add]
    _ ≤ 9 * (16 * X + (C * 4 : ℝ≥0) * X + C * (C' * X)) := by gcongr
    _ = (9 * (16 + C * 4 + C * C') : ℝ≥0) * X := by push_cast; ring
    _ ≤ _ := by
        rw [ENNReal.coe_add]
        gcongr
        exact le_add_self

/-- (PP): the full principal part approximation. -/
theorem principal_part (n : ℕ) {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam) : ∃ C : ℝ≥0,
    ∀ a : Coeff (L2V n) lam Lam, IsMult a → ∃ γ : ℤ → E n → EuclideanSpace ℂ (Fin n),
      (∀ k, Measurable (γ k)) ∧
      ∀ x : H1g n, ∑' k : ℤ, ∫⁻ y,
        ‖(sys n).theta a (2 ^ k) ((sys n).D x) y - ⟪γ k y, avg k ((sys n).D x) y⟫_ℂ‖ₑ ^ 2 ≤
        C * ‖(sys n).D x‖ₑ ^ 2 := by
  obtain ⟨C, hC⟩ := principal_part_gamma n hlam hle
  exact ⟨C, fun a ha => ⟨gamma a, (hC a ha).1, (hC a ha).2.2⟩⟩

end Kato
