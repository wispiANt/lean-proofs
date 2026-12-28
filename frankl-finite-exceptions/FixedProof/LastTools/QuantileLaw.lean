module

public import FixedProof.LastTools.Bisect

@[expose] public section

/-!
# The law of the quantile, and a pointwise bound for its deviation
-/

open Finset MeasureTheory ProbabilityTheory

namespace LastTools

/-- The standard normal law on the line. -/
noncomputable abbrev gam : Measure ℝ := gaussianReal 0 1

lemma gam_Iic (x : ℝ) : gam (Set.Iic x) = ENNReal.ofReal (Phi x) := by
  rw [Phi_eq_gaussian, ofReal_measureReal]

lemma gam_Phi_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : gam {x | Phi x ≤ u} = ENNReal.ofReal u := by
  rcases h0.eq_or_lt with rfl | h0
  · have : {x | Phi x ≤ 0} = ∅ := by
      ext x; simp [Phi_pos x]
    rw [this]; simp
  rcases h1.eq_or_lt with rfl | h1
  · have : {x | Phi x ≤ 1} = Set.univ := by
      ext x; simp [(Phi_lt_one x).le]
    rw [this]; simp
  obtain ⟨a, ha⟩ : ∃ a, u < Phi a := (tendsto_Phi.eventually (lt_mem_nhds h1)).exists
  obtain ⟨b, hb⟩ : ∃ b, 1 - u < Phi b := (tendsto_Phi.eventually (lt_mem_nhds (by linarith))).exists
  obtain ⟨c, hc⟩ : u ∈ Set.range Phi := mem_range_of_exists_le_of_exists_ge continuous_Phi
    ⟨-b, by rw [Phi_neg]; linarith⟩ ⟨a, ha.le⟩
  have : {x | Phi x ≤ u} = Set.Iic c := by
    ext x; rw [← hc]; exact strictMono_Phi.le_iff_le
  rw [this, gam_Iic, hc]

lemma qhyp_le_iff {l k s : ℕ} (hk : k ≤ l) (hs : s ≤ l) {u : ℝ} (hu : u ≤ 1) (a : ℕ) :
    qhyp l k s u ≤ a ↔ u ≤ ∑ b ∈ range (a + 1), hyp l k s b := by
  constructor
  · intro h
    exact (qhyp_mem hk hs hu).trans (sum_le_sum_of_subset_of_nonneg
      (range_subset_range.2 (by omega)) fun _ _ _ => hyp_nonneg _ _ _ _)
  · intro h; exact Nat.sInf_le h

lemma cdf_le_one {l k s : ℕ} (hk : k ≤ l) (hs : s ≤ l) (a : ℕ) :
    ∑ b ∈ range a, hyp l k s b ≤ 1 := by
  have := cdf_add_hT hk hs a
  linarith [hT_nonneg l k s a]

/-- **The quantile has the hypergeometric law.** -/
theorem gam_qhyp {l k s : ℕ} (hk : k ≤ l) (hs : s ≤ l) (a : ℕ) :
    gam {x | qhyp l k s (Phi x) = a} = ENNReal.ofReal (hyp l k s a) := by
  have F0 : ∀ a, 0 ≤ ∑ b ∈ range a, hyp l k s b := fun a => sum_nonneg fun _ _ => hyp_nonneg _ _ _ _
  have e : {x | qhyp l k s (Phi x) = a} = {x | Phi x ≤ ∑ b ∈ range (a + 1), hyp l k s b} \
      {x | Phi x ≤ ∑ b ∈ range a, hyp l k s b} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
    rw [← qhyp_le_iff hk hs (Phi_lt_one x).le]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [Phi_pos x]
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
      rw [← qhyp_le_iff hk hs (Phi_lt_one x).le]; omega
  have hm : MeasurableSet {x | Phi x ≤ ∑ b ∈ range a, hyp l k s b} :=
    measurableSet_le continuous_Phi.measurable measurable_const
  rw [e, measure_sdiff _ hm.nullMeasurableSet (measure_ne_top _ _), gam_Phi_le (F0 _) (cdf_le_one hk hs _),
    gam_Phi_le (F0 _) (cdf_le_one hk hs _), ← ENNReal.ofReal_sub _ (F0 _), sum_range_succ,
    add_sub_cancel_left]
  intro x hx
  exact le_trans hx (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
    fun _ _ _ => hyp_nonneg _ _ _ _)

lemma measurable_qhyp {l k s : ℕ} (hk : k ≤ l) (hs : s ≤ l) :
    Measurable fun x => qhyp l k s (Phi x) := by
  refine measurable_of_Iic fun a => ?_
  have : (fun x => qhyp l k s (Phi x)) ⁻¹' Set.Iic a =
      {x | Phi x ≤ ∑ b ∈ range (a + 1), hyp l k s b} := by
    ext x; exact qhyp_le_iff hk hs (Phi_lt_one x).le a
  rw [this]
  exact measurableSet_le continuous_Phi.measurable measurable_const

lemma Psi_lower (z : ℝ) : 0.1 * Real.exp (-z ^ 2) ≤ Psi z := by
  have := le_Psi (abs_nonneg z)
  rw [sq_abs] at this
  exact this.trans (Psi_anti (le_abs_self z))

lemma dev_of_tail {l u z : ℝ} (hl : 0 < l) (h : Psi z ≤ 2 * Real.exp (-(2 * u ^ 2 / l))) :
    u ^ 2 ≤ 2 * l * (1 + z ^ 2) := by
  have h1 := (Psi_lower z).trans h
  have h2 : Real.exp (-z ^ 2) ≤ Real.exp (3 + -(2 * u ^ 2 / l)) := by
    rw [Real.exp_add]
    have : (20 : ℝ) ≤ Real.exp 3 := by
      have h3 := Real.exp_one_gt_d9
      have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc (20 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) h3.le 3
    have h4 := mul_le_mul_of_nonneg_right this (Real.exp_pos (-(2 * u ^ 2 / l))).le
    linarith
  have h3 := Real.exp_le_exp.1 h2
  have h4 : 2 * u ^ 2 / l ≤ 3 + z ^ 2 := by linarith
  rw [div_le_iff₀ hl] at h4
  nlinarith [mul_nonneg hl.le (sq_nonneg z)]

/-- **Pointwise deviation of the quantile**, for all parameters. -/
theorem qhyp_dev {l k s : ℕ} (hl : 0 < l) (hk : k ≤ l) (hs : s ≤ l) (z : ℝ) :
    ((qhyp l k s (Phi z) : ℝ) - s * (k / l)) ^ 2 ≤ 2 * l * (1 + z ^ 2) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have triv : (0 : ℝ) ≤ 2 * l * (1 + z ^ 2) := by positivity
  obtain ⟨a1, a2, a3, -⟩ := qhyp_support hk hs z
  obtain ⟨-, t2⟩ := qhyp_tail hk hs z
  have m1 := qhyp_mem hk hs (Phi_lt_one z).le
  set a := qhyp l k s (Phi z) with ha
  rcases le_total 0 ((a : ℝ) - s * (k / l)) with h | h
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have : a = 0 := by omega
      rw [this]; simpa using triv
    · exact dev_of_tail hl0 (t2.trans (hT_far hk hk0 hs h le_rfl))
  · have h1 : 0 ≤ (s : ℝ) * (k / l) - a := by linarith
    rw [show ((a : ℝ) - s * (k / l)) ^ 2 = ((s : ℝ) * (k / l) - a) ^ 2 by ring, ← neg_sq z]
    rcases Nat.eq_zero_or_pos (l - k) with hk0 | hk0
    · have e1 : k = l := by omega
      have e2 : a = s := by omega
      have : (s : ℝ) * (k / l) - a = 0 := by rw [e2, e1, div_self hl0.ne']; ring
      rw [this, neg_sq]; simpa using triv
    · refine dev_of_tail hl0 (le_trans ?_ (hT_far (a := s - a) (Nat.sub_le l k) hk0 hs h1 ?_))
      · rw [Psi_neg, hT_reflect hk a1]; exact m1
      · rw [Nat.cast_sub a1, Nat.cast_sub hk]
        refine le_of_eq ?_
        field_simp; ring

/-- The exponential moment of `1 + Z²`. -/
lemma lintegral_exp_sq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 4) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * (1 + x ^ 2))) ∂gam ≤ ENNReal.ofReal (Real.exp (3 * t)) := by
  have hb : 0 < 1 / 2 - t := by linarith
  have hpi := Real.pi_pos
  rw [gam, gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  have e : ∀ x : ℝ, (gaussianPDF 0 1 * fun x => ENNReal.ofReal (Real.exp (t * (1 + x ^ 2)))) x =
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp t * Real.exp (-(1 / 2 - t) * x ^ 2)) := by
    intro x
    rw [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal]
    congr 1
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  rw [lintegral_congr e, ← ofReal_integral_eq_lintegral_ofReal
    ((integrable_exp_neg_mul_sq hb).const_mul _) (ae_of_all _ fun x => by positivity),
    integral_const_mul, integral_gaussian]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : √(Real.pi / (1 / 2 - t)) ≤ √(2 * Real.pi) * Real.exp (2 * t) := by
    rw [← Real.sqrt_sq (Real.exp_pos (2 * t)).le, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h3 : 1 + 4 * t ≤ Real.exp (2 * t) ^ 2 := by
      rw [← Real.exp_nat_mul]
      have := Real.add_one_le_exp (4 * t)
      rw [show ((2 : ℕ) : ℝ) * (2 * t) = 4 * t by push_cast; ring]; linarith
    rw [div_le_iff₀ hb]
    have h4 : 1 ≤ 2 * (1 / 2 - t) * (1 + 4 * t) := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 2 * (1 / 2 - t))
    have h6 := mul_le_mul_of_nonneg_left (h4.trans h5) hpi.le
    linarith
  have h7 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  calc _ ≤ (√(2 * Real.pi))⁻¹ * Real.exp t * (√(2 * Real.pi) * Real.exp (2 * t)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = Real.exp (t + 2 * t) := by rw [Real.exp_add]; field_simp
    _ = _ := by congr 1; ring

end LastTools
