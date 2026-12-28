module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Deriv
public import Joined.G4Half.Half
public import Joined.PriceNoiseDensity

@[expose] public section

/-! Isoperimetry from two different sets, and the enlargement bound. -/

open MeasureTheory ProbabilityTheory Real Module Set Filter Topology

open Diffuse.PriceNoise

namespace HalfBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma stdGaussian_neg {B : Set E} (hB : MeasurableSet B) :
    (stdGaussian E).real {z | -z ∈ B} = (stdGaussian E).real B := by
  have h := stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := E))
  have hm : Measurable (LinearIsometryEquiv.neg ℝ (E := E)) :=
    (LinearIsometryEquiv.neg ℝ (E := E)).continuous.measurable
  have h2 := map_measureReal_apply (μ := stdGaussian E) hm hB
  rw [h] at h2
  exact h2.symm

/-- Gaussian isoperimetry in the form needed here. -/
theorem iso {A : Set E} (hA : IsClosed A) {d : ℝ} (hd : 0 < d) {a : ℝ}
    (ha : Phi a ≤ (stdGaussian E).real A) :
    Phi (a + d) ≤ (stdGaussian E).real (Metric.thickening d A) := by
  have hAm := hA.measurableSet
  have hTo : IsOpen (Metric.thickening d A) := Metric.isOpen_thickening
  set B := (Metric.thickening d A)ᶜ with hB
  have hBc : IsClosed B := hTo.isClosed_compl
  have hBr : (stdGaussian E).real B = 1 - (stdGaussian E).real (Metric.thickening d A) :=
    probReal_compl_eq_one_sub hTo.measurableSet
  have hmono : (stdGaussian E).real A ≤ (stdGaussian E).real (Metric.thickening d A) :=
    measureReal_mono (Metric.self_subset_thickening hd A)
  have hA0 := (Phi_pos a).trans_le ha
  rcases (measureReal_nonneg (μ := stdGaussian E) (s := B)).eq_or_lt with h0 | h0
  · have : (stdGaussian E).real (Metric.thickening d A) = 1 := by linarith
    rw [this]; exact (Phi_lt_one _).le
  obtain ⟨b, hb⟩ := exists_Phi_eq h0 (by linarith)
  have hAn : A.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; simp [h] at hA0
  have hBn : B.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; simp [h] at h0
  have hdist : ∀ x : E, d ≤ Metric.infDist x A + Metric.infDist x B := by
    intro x
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨y, hy, hy1⟩ := (Metric.infDist_lt_iff hAn).1
      (show Metric.infDist x A < Metric.infDist x A + δ / 2 by linarith)
    obtain ⟨z, hz, hz1⟩ := (Metric.infDist_lt_iff hBn).1
      (show Metric.infDist x B < Metric.infDist x B + δ / 2 by linarith)
    have h1 : d ≤ dist z y := by
      by_contra hcon
      exact hz (Metric.mem_thickening_iff.2 ⟨y, hy, not_le.1 hcon⟩)
    have h2 := dist_triangle z x y
    rw [dist_comm z x] at h2
    linarith
  have hneg : ∀ x : E, Metric.infDist (-x) {z | -z ∈ B} = Metric.infDist x B := by
    intro x
    have h := Metric.infDist_image (x := x) (t := B) (LinearIsometryEquiv.neg ℝ (E := E)).isometry
    have e : (LinearIsometryEquiv.neg ℝ (E := E)) '' B = {z | -z ∈ B} := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hz; exact ⟨-z, hz, by simp⟩
    rw [e] at h
    exact h
  have key := dist_sum_le (ι := Fin 2) (by simp) (A := ![A, {z | -z ∈ B}])
    (by intro i; fin_cases i
        · exact hA
        · exact hBc.preimage continuous_neg) hd
    (by intro x hx
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hx ⊢
        have : x 1 = -x 0 := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hx
        rw [this, hneg]; exact hdist _)
    (a := ![a, b]) (by
      intro i; fin_cases i
      · exact ha
      · change Phi b ≤ (stdGaussian E).real {z | -z ∈ B}
        rw [stdGaussian_neg hBc.measurableSet, hb])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at key
  have h1 : Phi (a + d) ≤ Phi (-b) := strictMono_Phi.monotone (by linarith)
  rw [Phi_neg, hb] at h1
  linarith

/-! ### One dimension -/

lemma phi_shift (a : ℝ) : phi (a - 1) = phi a * rexp (a - 1 / 2) := by
  rw [phi_eq, phi_eq, mul_assoc, ← exp_add]; congr 2; ring

lemma Phi_shift_le {a : ℝ} (ha : a ≤ 0) : Phi (a - 1) ≤ rexp (-1 / 2) * Phi a := by
  let F : ℝ → ℝ := fun x ↦ rexp (-1 / 2) * Phi x - Phi (x - 1)
  have hF : ∀ x, HasDerivAt F (rexp (-1 / 2) * phi x - phi (x - 1)) x := fun x ↦
    ((hasDerivAt_Phi x).const_mul _).sub ((hasDerivAt_Phi (x - 1)).comp_sub_const x 1)
  have hm : MonotoneOn F (Iic 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic 0)
      (fun x _ ↦ (hF x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hF x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Iic] at hx
    rw [(hF x).deriv, phi_shift, mul_comm (rexp _), ← mul_sub]
    refine mul_nonneg (phi_pos x).le (sub_nonneg.2 (exp_le_exp.2 ?_))
    have : x < 0 := hx
    linarith
  have hl : Tendsto F atBot (𝓝 (rexp (-1 / 2) * 0 - 0)) :=
    (tendsto_Phi_atBot.const_mul _).sub
      (tendsto_Phi_atBot.comp (tendsto_atBot_add_const_right _ (-1) tendsto_id))
  have h0 : 0 ≤ F a := by
    refine le_of_tendsto (by simpa using hl) ?_
    filter_upwards [eventually_le_atBot a] with x hx
    exact hm (hx.trans ha) ha hx
  simp only [F] at h0; linarith

lemma exp_half_bounds : 3 / 5 < rexp (-1 / 2) ∧ rexp (-1 / 2) < 61 / 100 := by
  have h1 := exp_one_lt_d9
  have h2 := exp_one_gt_d9
  have h3 : rexp (-1 / 2) * rexp (-1 / 2) * rexp 1 = 1 := by
    rw [← exp_add, ← exp_add]; norm_num
  have h4 := exp_pos (-1 / 2 : ℝ)
  constructor <;> by_contra hcon <;> push Not at hcon <;> nlinarith

lemma Phi_step_neg {a d : ℝ} (ha : a ≤ 0) (h0 : 0 ≤ d) (h1 : d ≤ 1) :
    1 / 5 * d * Phi a ≤ Phi (a + d) - Phi a := by
  obtain ⟨e1, e2⟩ := exp_half_bounds
  have h2 : Phi a - Phi (a - 1) ≤ phi a := by
    rw [Phi_sub]
    have : ∫ t in (a - 1)..a, phi t ≤ ∫ _t in (a - 1)..a, phi a := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (continuous_phi.intervalIntegrable _ _) (by simp) fun t ht ↦ phi_le_of_abs_le ?_
      rw [abs_of_nonpos ha, abs_of_nonpos (ht.2.trans ha)]; linarith [ht.2]
    simpa using this
  have h3 : rexp (-1 / 2) * (d * phi a) ≤ Phi (a + d) - Phi a := by
    rw [Phi_sub]
    have : ∫ _t in a..(a + d), rexp (-1 / 2) * phi a ≤ ∫ t in a..(a + d), phi t := by
      refine intervalIntegral.integral_mono_on (by linarith) (by simp)
        (continuous_phi.intervalIntegrable _ _) fun t ht ↦ ?_
      rw [phi_eq, phi_eq, mul_left_comm, ← exp_add]
      gcongr
      have : t ≤ 1 := by linarith [ht.2]
      nlinarith [ht.1, ht.2]
    simpa using this
  have h4 := Phi_shift_le ha
  have h5 := Phi_pos a
  have h6 : 39 / 100 * Phi a ≤ phi a := by nlinarith
  have h7 : 1 / 5 * Phi a ≤ rexp (-1 / 2) * phi a := by nlinarith [phi_pos a]
  have h8 := mul_le_mul_of_nonneg_left h7 h0
  linarith

lemma convexOn_Phi : ConvexOn ℝ (Iic 0) Phi := by
  refine MonotoneOn.convexOn_of_deriv (convex_Iic 0) continuous_Phi.continuousOn
    (fun x _ ↦ (hasDerivAt_Phi x).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy hxy
  rw [interior_Iic] at hx hy
  rw [(hasDerivAt_Phi x).deriv, (hasDerivAt_Phi y).deriv]
  refine phi_le_of_abs_le ?_
  rw [abs_of_neg (show x < 0 from hx), abs_of_neg (show y < 0 from hy)]; linarith

lemma Phi_step_pos {a d : ℝ} (ha : 0 ≤ a) (h0 : 0 ≤ d) (h1 : d ≤ 1) :
    1 / 5 * d * (1 - Phi a) ≤ Phi (a + d) - Phi a := by
  obtain ⟨e1, e2⟩ := exp_half_bounds
  have h2 := convexOn_Phi.2 (show -a ∈ Iic (0 : ℝ) by simpa using ha)
    (show -a - 1 ∈ Iic (0 : ℝ) by simp only [mem_Iic]; linarith)
    (show 0 ≤ 1 - d by linarith) h0 (by ring)
  simp only [smul_eq_mul] at h2
  rw [show (1 - d) * -a + d * (-a - 1) = -(a + d) by ring] at h2
  have h3 := Phi_shift_le (a := -a) (by linarith)
  have h4 := Phi_pos (-a)
  rw [Phi_neg (a + d)] at h2
  rw [Phi_neg a] at h2 h3 h4
  have h5 : d * Phi (-a - 1) ≤ d * (61 / 100 * (1 - Phi a)) :=
    mul_le_mul_of_nonneg_left (h3.trans (by nlinarith)) h0
  nlinarith

lemma Phi_step (a : ℝ) {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) :
    1 / 5 * d * (Phi a * (1 - Phi a)) ≤ Phi (a + d) - Phi a := by
  have h2 := Phi_pos a
  have h3 := Phi_lt_one a
  have h4 : 0 ≤ 1 / 5 * d := by positivity
  rcases le_total a 0 with ha | ha
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ h4) (Phi_step_neg ha h0 h1)
    nlinarith
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ h4) (Phi_step_pos ha h0 h1)
    nlinarith

/-- **Enlargement.** -/
theorem enlargement {A : Set E} (hA : IsClosed A) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    1 / 5 * d * ((stdGaussian E).real A * (1 - (stdGaussian E).real A)) ≤
      (stdGaussian E).real (Metric.thickening d A \ A) := by
  rw [measureReal_sdiff (Metric.self_subset_thickening hd A) hA.measurableSet]
  have hmono : (stdGaussian E).real A ≤ (stdGaussian E).real (Metric.thickening d A) :=
    measureReal_mono (Metric.self_subset_thickening hd A)
  rcases (measureReal_nonneg (μ := stdGaussian E) (s := A)).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  rcases (measureReal_le_one (μ := stdGaussian E) (s := A)).eq_or_lt with h1 | h1
  · rw [h1] at hmono ⊢; simpa using hmono
  obtain ⟨a, ha⟩ := exists_Phi_eq h0 h1
  have h2 := iso hA hd ha.le
  have h3 := Phi_step a hd.le hd1
  rw [ha] at h3; linarith

/-- The same for the closed neighbourhood. -/
theorem enlargement_closed {A : Set E} (hA : IsClosed A) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    1 / 5 * d * ((stdGaussian E).real A * (1 - (stdGaussian E).real A)) ≤
      (stdGaussian E).real (Metric.cthickening d A \ A) :=
  (enlargement hA hd hd1).trans
    (measureReal_mono (sdiff_subset_sdiff_left (Metric.thickening_subset_cthickening d A)))

end HalfBound
