module

public import Joined.G4Half.LinPart
public import Joined.G4Half.Several
public import Joined.PriceNoiseDensity

@[expose] public section

/-! Stability: a set without zero sums and of measure near one half is close to a half space. -/

open MeasureTheory ProbabilityTheory Real Module Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

open Diffuse.PriceNoise

namespace HalfBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- If `r-2` points of `A` have sum `-2y`, the score at `y` is at most zero. -/
lemma score_nonpos_of_rows {m : ℕ} {A : Set E} (hA : MeasurableSet A)
    (hno : ∀ x : Fin (m + 2) → E, (∀ i, x i ∈ A) → ∑ i, x i ≠ 0)
    (h0 : 0 < (stdGaussian E).real A) (h1 : (stdGaussian E).real A < 1) {t : ℝ} (ht : 0 < t)
    {x : Fin m → E} (hx : ∀ k, x k ∈ A) : score A t ((-(1 / 2) : ℝ) • ∑ k, x k) ≤ 0 := by
  set y := (-(1 / 2) : ℝ) • ∑ k, x k with hy
  have p1 := heat_ind_pos hA h0 ht y
  have p2 := heat_ind_lt_one hA h1 ht y
  rw [heat_ind hA] at p1 p2
  unfold score
  rw [probit_le_iff p1 p2, Phi_zero]
  set J := {z : E | y + √t • z ∈ A} with hJ
  have hJm : MeasurableSet J :=
    hA.preimage (Continuous.measurable (by fun_prop : Continuous fun z : E ↦ y + √t • z))
  have hn := stdGaussian_neg hJm
  have hJm' : MeasurableSet {z : E | -z ∈ J} := hJm.preimage measurable_neg
  have hdis : Disjoint J {z | -z ∈ J} := by
    rw [Set.disjoint_left]
    intro z hz hz'
    have h2 : y + √t • z ∈ A := hz
    have h3 : y + √t • -z ∈ A := hz'
    refine hno (Fin.cons (y + √t • z) (Fin.cons (y + √t • -z) x)) (fun i ↦ ?_) ?_
    · refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i
      · simpa using h2
      · simpa using h3
      · simpa using hx i
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have : ∑ k, x k = (-2 : ℝ) • y := by rw [hy, smul_smul]; norm_num
      rw [this]; module
  have h4 := measureReal_union (μ := stdGaussian E) hdis hJm'
  have h5 : (stdGaussian E).real (J ∪ {z | -z ∈ J}) ≤ 1 := measureReal_le_one
  linarith

lemma rh_eq (m : ℕ) : rh m = rho (m + 2) := by
  unfold rh rho; push_cast; congr 1; ring

/-- The part of `A` on the wrong side of the linear part is small. -/
lemma wrong_side {m : ℕ} (hm : 1 ≤ m) {A : Set E} (hA : MeasurableSet A)
    (hno : ∀ x : Fin (m + 2) → E, (∀ i, x i ∈ A) → ∑ i, x i ≠ 0)
    (h0 : 0 < (stdGaussian E).real A) (h1 : (stdGaussian E).real A < 1) {b : E}
    (hi : Integrable (fun x ↦ (us (m + 2) A x - ⟪b, x⟫) ^ 2) (stdGaussian E)) {δ : ℝ}
    (hδ : 0 < δ) :
    δ ^ 2 * ‖b‖ ^ 2 / 2 * (sevC m *
      (stdGaussian E).real (A ∩ {x | ⟪b, x⟫ ≤ -(δ * ‖b‖)}) ^ sevE m) ≤
      ∫ x, (us (m + 2) A x - ⟪b, x⟫) ^ 2 ∂(stdGaussian E) := by
  have hr : 3 ≤ m + 2 := by omega
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hD0 : 0 ≤ ∫ x, (us (m + 2) A x - ⟪b, x⟫) ^ 2 ∂(stdGaussian E) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hE : sevE m ≠ 0 := by unfold sevE; positivity
  set B := A ∩ {x | ⟪b, x⟫ ≤ -(δ * ‖b‖)} with hB
  have hBm : MeasurableSet B :=
    hA.inter (measurableSet_le (by fun_prop) measurable_const)
  have hBle : (stdGaussian E).real B ≤ (stdGaussian E).real A := measureReal_mono inter_subset_left
  rcases (measureReal_nonneg (μ := stdGaussian E) (s := B)).eq_or_lt with hB0 | hB0
  · rw [← hB0, zero_rpow hE]; simpa using hD0
  have hs := tm_pos hr
  have hs2 := tm_le hr
  have ht : 0 < 1 - tm (m + 2) := by linarith
  have hsq : 0 < √(tm (m + 2)) := sqrt_pos.2 hs
  set f : E → ℝ := fun y ↦ (score A (1 - tm (m + 2)) y - ⟪b, y⟫ / √(tm (m + 2))) ^ 2 with hf
  have hfm : Measurable f := by
    have := (lipschitz_score hA h0 h1 ht 1).continuous.measurable
    simp only [one_smul] at this
    exact (this.sub (by fun_prop)).pow_const 2
  have hfu : ∀ x, f (√(tm (m + 2)) • x) = (us (m + 2) A x - ⟪b, x⟫) ^ 2 := by
    intro x
    simp only [hf, us, real_inner_smul_right, mul_div_cancel_left₀ _ hsq.ne']
  set c := δ ^ 2 * ‖b‖ ^ 2 / 2 with hc
  have hc0 : 0 ≤ c := by positivity
  set ν := (Measure.pi fun _ : Fin m ↦ stdGaussian E).prod
    (Measure.pi fun _ : Fin m ↦ stdGaussian E)
  have hset : MeasurableSet {y | c ≤ f y} := measurableSet_le measurable_const hfm
  have hsub : {ω : (Fin m → E) × (Fin m → E) | ∀ k, srow m ω k ∈ B} ⊆
      {ω | c ≤ f ((-(1 / 2) : ℝ) • ∑ k, srow m ω k)} := by
    intro ω hω
    have hω' : ∀ k, srow m ω k ∈ B := hω
    have a1 := score_nonpos_of_rows hA hno h0 h1 ht (x := fun k ↦ srow m ω k) fun k ↦ (hω' k).1
    set y := (-(1 / 2) : ℝ) • ∑ k, srow m ω k with hy
    have a2 : δ * ‖b‖ / 2 ≤ ⟪b, y⟫ := by
      have a3 : ∑ k, ⟪b, srow m ω k⟫ ≤ ∑ _k : Fin m, -(δ * ‖b‖) :=
        Finset.sum_le_sum fun k _ ↦ (hω' k).2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at a3
      rw [hy, real_inner_smul_right, inner_sum]
      have : 0 ≤ δ * ‖b‖ := by positivity
      nlinarith
    have a4 : δ * ‖b‖ / 2 / √(tm (m + 2)) ≤
        ⟪b, y⟫ / √(tm (m + 2)) - score A (1 - tm (m + 2)) y := by
      have := div_le_div_of_nonneg_right a2 hsq.le
      linarith
    change c ≤ (score A (1 - tm (m + 2)) y - ⟪b, y⟫ / √(tm (m + 2))) ^ 2
    have a5 : 0 ≤ δ * ‖b‖ / 2 / √(tm (m + 2)) := by positivity
    calc c ≤ (δ * ‖b‖ / 2 / √(tm (m + 2))) ^ 2 := by
          rw [div_pow, sq_sqrt hs.le, le_div_iff₀ hs, hc]
          have : 0 ≤ δ ^ 2 * ‖b‖ ^ 2 := by positivity
          nlinarith
      _ ≤ (⟪b, y⟫ / √(tm (m + 2)) - score A (1 - tm (m + 2)) y) ^ 2 := by gcongr
      _ = _ := by ring
  have hfam := isFam_smid (E := E) hm
  rw [rh_eq] at hfam
  have hsmid : Measurable fun ω : (Fin m → E) × (Fin m → E) ↦
      (-(1 / 2) : ℝ) • ∑ k, srow m ω k := hfam.meas ()
  have hlaw : ν.real {ω | c ≤ f ((-(1 / 2) : ℝ) • ∑ k, srow m ω k)} =
      (stdGaussian E).real {x | c ≤ f (√(tm (m + 2)) • x)} := by
    have h2 := hfam.integral_eq (isFam_scale (E := E) hs.le)
      (F := fun p ↦ indicator {y | c ≤ f y} (1 : E → ℝ) (p ()))
      ((measurable_one.indicator hset).comp (measurable_pi_apply ()))
    have h3 := integral_indicator_one (μ := ν) (hset.preimage hsmid)
    have h4 := integral_indicator_one (μ := stdGaussian E) (hset.preimage
      (by fun_prop : Measurable fun x : E ↦ √(tm (m + 2)) • x))
    exact h3.symm.trans (h2.trans h4)
  have hP := several hm hBm hB0 (hBle.trans_lt h1)
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := stdGaussian E)
    (f := fun x ↦ f (√(tm (m + 2)) • x)) (Eventually.of_forall fun x ↦ sq_nonneg _)
    (by simpa only [hfu] using hi) c
  simp only [hfu] at hmark
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hc0) hmark
  refine hP.trans ((measureReal_mono hsub).trans ?_)
  rw [hlaw]; simp only [hfu]; exact le_rfl

/-- Half spaces and strips. -/
lemma strip_measure {a : E} (ha : ‖a‖ = 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    (stdGaussian E).real {x | 0 < ⟪a, x⟫} = 1 / 2 ∧
    (stdGaussian E).real {x | -δ < ⟪a, x⟫ ∧ ⟪a, x⟫ ≤ 0} ≤ δ := by
  have hm : Measurable fun x : E ↦ ⟪a, x⟫ := by fun_prop
  have e : ∀ S : Set ℝ, MeasurableSet S →
      (stdGaussian E).real ((fun x ↦ ⟪a, x⟫) ⁻¹' S) = (gaussianReal 0 1).real S := by
    intro S hS
    rw [← map_inner ha, map_measureReal_apply hm hS]
  constructor
  · have h1 := e (Ioi 0) measurableSet_Ioi
    have h2 := probReal_compl_eq_one_sub (μ := gaussianReal 0 1) (measurableSet_Iic (a := (0 : ℝ)))
    rw [compl_Iic] at h2
    have h3 := Phi_zero
    unfold Phi at h3
    change (stdGaussian E).real ((fun x ↦ ⟪a, x⟫) ⁻¹' Ioi 0) = _
    rw [h1, h2, h3]; norm_num
  · have h1 := e (Ioc (-δ) 0) measurableSet_Ioc
    change (stdGaussian E).real ((fun x ↦ ⟪a, x⟫) ⁻¹' Ioc (-δ) 0) ≤ _
    rw [h1, ← Iic_sdiff_Iic, measureReal_sdiff (Iic_subset_Iic.2 (by linarith)) measurableSet_Iic]
    change Phi 0 - Phi (-δ) ≤ δ
    have h2 := (abs_le.1 (abs_Phi_sub (-δ))).1
    rw [abs_neg, abs_of_nonneg hδ] at h2
    rw [Phi_zero]; linarith

/-- **Stability.** -/
theorem stable {r : ℕ} (hr : 3 ≤ r) : ∃ C α ε₀ : ℝ, 0 < C ∧ 0 < α ∧ 0 < ε₀ ∧
    ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (A : Set E), MeasurableSet A →
      (∀ x : Fin r → E, (∀ i, x i ∈ A) → ∑ i, x i ≠ 0) →
      ∀ e : ℝ, 0 < e → e ≤ ε₀ → 1 / 2 - e ≤ (stdGaussian E).real A →
      ∃ a : E, ‖a‖ = 1 ∧ (stdGaussian E).real (symmDiff A {x | 0 < ⟪a, x⟫}) ≤ C * e ^ α ∧
        ∀ v : E, (∀ x ∈ A, ∀ t : ℝ, 0 ≤ t → x + t • v ∈ A) → 0 ≤ ⟪a, v⟫ := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  have hm : 1 ≤ m := by omega
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by push_cast; linarith
  set θ := expo ((m + 2 : ℕ) : ℝ) with hθd
  have hθ : 0 < θ := expo_pos hr2
  have hθ1 : θ ≤ 1 := by
    rw [hθd]; unfold expo
    refine (mul_le_of_le_one_left (exp_pos _).le ?_).trans (exp_le_one_iff.2 (by linarith))
    rw [div_le_one (by positivity)]; linarith
  set K := nearC ((m + 2 : ℕ) : ℝ) with hKd
  have hK : 0 < K := by rw [hKd]; unfold nearC; positivity
  set c₀ : ℝ := 1 / (2 ^ (m + 2 + 3) + 1) with hc₀
  have hc₀p : 0 < c₀ := by positivity
  set P := sevE m with hPd
  have hP1 : 1 ≤ P := by rw [hPd]; unfold sevE; nlinarith
  have hP : 0 < P := by linarith
  have hS : 0 < sevC m := exp_pos _
  set K' := 8 * K / (sevC m * c₀ ^ 2) with hK'
  have hK'0 : 0 < K' := by positivity
  set α := θ / (4 * P) with hα
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ θ / 4 := by
    rw [hα]; exact div_le_div_of_nonneg_left hθ.le (by norm_num) (by linarith)
  refine ⟨2 * K' ^ (1 / P) + 3, α, min (1 / 10) ((c₀ ^ 2 / (4 * K)) ^ (1 / θ)), by positivity,
    hα0, lt_min (by norm_num) (by positivity), ?_⟩
  intro E _ _ _ _ _ A hA hno e he heε hAe
  have he1 : e ≤ 1 / 10 := heε.trans (min_le_left _ _)
  have he2 : K * e ^ θ ≤ (c₀ / 2) ^ 2 := by
    have h1 := rpow_le_rpow he.le (heε.trans (min_le_right _ _)) hθ.le
    rw [← rpow_mul (by positivity), one_div_mul_cancel hθ.ne', rpow_one] at h1
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hhalf := half_bound (by omega) hA hno
  have h0 : 0 < (stdGaussian E).real A := by linarith
  have h1 : (stdGaussian E).real A < 1 := by linarith
  obtain ⟨b, hbi, hbD, hbn, hbv⟩ := lin_part hr hA hno (by linarith) h1
  set D := ∫ x, (us (m + 2) A x - ⟪b, x⟫) ^ 2 ∂(stdGaussian E) with hD
  have hDe : D ≤ K * e ^ θ := hbD.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by linarith) (by linarith) hθ.le) hK.le)
  have hsD : √D ≤ c₀ / 2 := sqrt_le_iff.2 ⟨by positivity, hDe.trans he2⟩
  have hb0 : c₀ / 2 ≤ ‖b‖ := by
    have h2 : c₀ ≤ √D + ‖b‖ := by
      rw [hc₀, div_le_iff₀ (by positivity)]; linarith
    linarith
  have hbp : 0 < ‖b‖ := by linarith [half_pos hc₀p]
  set a := ‖b‖⁻¹ • b with had
  have ha : ‖a‖ = 1 := by
    rw [had, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hbp.ne']
  have hab : ∀ x, ⟪b, x⟫ = ‖b‖ * ⟪a, x⟫ := fun x ↦ by
    rw [had, real_inner_smul_left, mul_inv_cancel_left₀ hbp.ne']
  refine ⟨a, ha, ?_, fun v hv ↦ ?_⟩
  swap
  · have := hbv v hv
    rw [hab] at this
    exact nonneg_of_mul_nonneg_right this hbp
  set δ := e ^ (θ / 4) with hδd
  have hδ : 0 < δ := rpow_pos_of_pos he _
  have hw := wrong_side hm hA hno h0 h1 hbi hδ
  set B := A ∩ {x | ⟪b, x⟫ ≤ -(δ * ‖b‖)} with hB
  set p := (stdGaussian E).real B with hp
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hpP : p ^ P ≤ K' * e ^ (θ / 2) := by
    have h3 : δ ^ 2 = e ^ (θ / 2) := by
      rw [hδd, ← rpow_natCast, ← rpow_mul he.le]; congr 1; push_cast; ring
    have h4 : e ^ θ = e ^ (θ / 2) * e ^ (θ / 2) := by rw [← rpow_add he]; congr 1; ring
    have h5 : 0 < e ^ (θ / 2) := rpow_pos_of_pos he _
    have h6 : (c₀ / 2) ^ 2 ≤ ‖b‖ ^ 2 := by gcongr
    have h7 : 0 ≤ p ^ P := rpow_nonneg hp0 _
    have h8 : e ^ (θ / 2) * ((c₀ / 2) ^ 2 / 2 * (sevC m * p ^ P)) ≤
        e ^ (θ / 2) * (K * e ^ (θ / 2)) := by
      calc _ = e ^ (θ / 2) * (c₀ / 2) ^ 2 / 2 * (sevC m * p ^ P) := by ring
        _ ≤ δ ^ 2 * ‖b‖ ^ 2 / 2 * (sevC m * p ^ P) := by rw [h3]; gcongr
        _ ≤ D := hw
        _ ≤ K * e ^ θ := hDe
        _ = _ := by rw [h4]; ring
    have h9 := le_of_mul_le_mul_left h8 h5
    rw [hK', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hple : p ≤ K' ^ (1 / P) * e ^ α := by
    rcases hp0.eq_or_lt with h2 | h2
    · rw [← h2]; positivity
    have h3 := rpow_le_rpow (rpow_nonneg hp0 _) hpP (show 0 ≤ 1 / P by positivity)
    rw [← rpow_mul hp0, mul_one_div_cancel hP.ne', rpow_one, mul_rpow hK'0.le (by positivity),
      ← rpow_mul he.le] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine rpow_le_rpow_of_exponent_ge he (by linarith) ?_
    rw [hα, div_mul_div_comm, mul_one]
    exact div_le_div_of_nonneg_left hθ.le (by positivity) (by linarith)
  have hδα : δ ≤ e ^ α := rpow_le_rpow_of_exponent_ge he (by linarith) hα1
  have heα : e ≤ e ^ α := by
    calc e = e ^ (1 : ℝ) := (rpow_one e).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_ge he (by linarith) (by linarith)
  obtain ⟨hH, hstrip⟩ := strip_measure ha hδ.le
  set H := {x : E | 0 < ⟪a, x⟫} with hHd
  have hHm : MeasurableSet H := measurableSet_lt measurable_const (by fun_prop)
  have hAH : (stdGaussian E).real (A \ H) ≤ p + δ := by
    refine (measureReal_mono (s₂ := B ∪ {x | -δ < ⟪a, x⟫ ∧ ⟪a, x⟫ ≤ 0}) ?_).trans
      ((measureReal_union_le _ _).trans (by linarith))
    rintro x ⟨hx, hxH⟩
    have hx0 : ⟪a, x⟫ ≤ 0 := not_lt.1 hxH
    by_cases h2 : -δ < ⟪a, x⟫
    · exact Or.inr ⟨h2, hx0⟩
    · refine Or.inl ⟨hx, ?_⟩
      change ⟪b, x⟫ ≤ -(δ * ‖b‖)
      rw [hab]; push Not at h2; nlinarith
  have hHA : (stdGaussian E).real (H \ A) ≤ e + (stdGaussian E).real (A \ H) := by
    have h2 := measureReal_sdiff_add_inter (μ := stdGaussian E) (s := H) hA
    have h3 := measureReal_sdiff_add_inter (μ := stdGaussian E) (s := A) hHm
    rw [inter_comm] at h3
    linarith
  have hfin : (stdGaussian E).real (symmDiff A H) ≤ 2 * (p + δ) + e := by
    rw [Set.symmDiff_def]
    exact (measureReal_union_le _ _).trans (by linarith)
  refine hfin.trans ?_
  have : (2 * K' ^ (1 / P) + 3) * e ^ α = 2 * (K' ^ (1 / P) * e ^ α) + 3 * e ^ α := by ring
  rw [this]; linarith

end HalfBound
