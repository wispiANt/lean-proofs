module
public import Critical.Beta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
namespace Critical

theorem pdf_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) : 0 ≤ betaPDFReal a b x := by
  by_cases h : 0 < x ∧ x < 1
  · exact (betaPDFReal_pos h.1 h.2 ha hb).le
  simp [betaPDFReal,h]

theorem pdf_total {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in (0 : ℝ)..1, betaPDFReal a b x = 1 := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (pdf_nonneg ha hb))
      (measurable_betaPDFReal a b).aestronglyMeasurable]
    change (∫⁻ x, betaPDF a b x).toReal = 1
    simp [lintegral_betaPDF_eq_one ha hb]
  intro x hx
  exact ite_eq_right (show ¬(0 < x ∧ x < 1) from hx)

theorem integral_strict {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hlt : ∀ x ∈ Ioo a b, f x < g x) :
    ∫ x in a..b, f x < ∫ x in a..b, g x := by
  apply intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
    hab.le hf.intervalIntegrable hg.intervalIntegrable
  · rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_of_forall_mem measurableSet_Ioo (fun x hx => (hlt x hx).le)
  · apply ne_of_gt
    apply lt_of_lt_of_le _ (measure_mono (show Ioo a b ⊆ {x | f x < g x} from fun x hx => hlt x hx))
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left Ioo_subset_Ioc_self]
    exact isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hab)

theorem beta_split {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in (0 : ℝ)..q, betaPDFReal a b x) + betaTail a b q = 1 := by
  have hi := pdf_integrable ha.le hb.le
  rw [betaTail, ite_eq_right hb.ne', zero_add,
    intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable,
    pdf_total ha hb]

theorem beta_interior {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : q ∈ Ioo (0 : ℝ) 1) :
    betaTail a b q ∈ Ioo (0 : ℝ) 1 := by
  have hi := pdf_integrable ha.le hb.le
  have hz : Integrable (fun _ : ℝ => (0 : ℝ)) := integrable_zero _ _ _
  have l := integral_strict hq.1 hz hi (fun _ hx => betaPDFReal_pos hx.1 (hx.2.trans hq.2) ha hb)
  have r := integral_strict hq.2 hz hi (fun _ hx => betaPDFReal_pos (hq.1.trans hx.1) hx.2 ha hb)
  simp only [intervalIntegral.integral_zero] at l r
  exact ⟨by simpa [betaTail,hb.ne'] using r, by linarith [beta_split (q := q) ha hb]⟩

private theorem log_pdf {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo (0 : ℝ) 1) :
    log (betaPDFReal a b x) = log (1 / beta a b) + (a-1)*log x + (b-1)*log (1-x) := by
  have H := (one_div_pos.mpr (beta_pos ha hb)).ne'
  have A := rpow_pos_of_pos hx.1 (a-1)
  have B := sub_pos.mpr hx.2
  rw [betaPDFReal, ite_eq_left (show 0 < x ∧ x < 1 from hx),
    log_mul (mul_ne_zero H A.ne') (rpow_pos_of_pos B _).ne', log_mul H A.ne',
    log_rpow hx.1, log_rpow B]

theorem log_ratio_strict {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hac : a < c) (hdb : d < b) :
    StrictMonoOn (fun x => log (betaPDFReal c d x) - log (betaPDFReal a b x)) (Ioo 0 1) := by
  intro x hx y hy h
  dsimp
  rw [log_pdf hc hd hx, log_pdf ha hb hx, log_pdf hc hd hy, log_pdf ha hb hy]
  have A := log_lt_log hx.1 h
  have B := log_lt_log (sub_pos.mpr hy.2) (sub_lt_sub_left h 1)
  nlinarith only [mul_pos (sub_pos.mpr hac) (sub_pos.mpr A),
    mul_pos (sub_pos.mpr hdb) (sub_pos.mpr B)]

theorem beta_strict {a b c d q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hac : a < c) (hdb : d < b) (hq : q ∈ Ioo (0 : ℝ) 1) :
    betaTail a b q < betaTail c d q := by
  have h := log_ratio_strict ha hb hc hd hac hdb
  have i := pdf_integrable ha.le hb.le
  have j := pdf_integrable hc.le hd.le
  rcases le_total (log (betaPDFReal c d q)) (log (betaPDFReal a b q)) with e|e
  · have lt := integral_strict hq.1 j i (by
      intro x hx
      have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hq.2⟩
      have H := h hx' hq hx.2
      dsimp at H
      exact (log_lt_log_iff (betaPDFReal_pos hx'.1 hx'.2 hc hd)
        (betaPDFReal_pos hx'.1 hx'.2 ha hb)).mp (by linarith))
    linarith [beta_split (q := q) ha hb, beta_split (q := q) hc hd]
  · simp only [betaTail, ite_eq_right hb.ne', ite_eq_right hd.ne', zero_add]
    apply integral_strict hq.2 i j
    intro x hx
    have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hq.1.trans hx.1, hx.2⟩
    have H := h hq hx' hx.1
    dsimp at H
    exact (log_lt_log_iff (betaPDFReal_pos hx'.1 hx'.2 ha hb)
      (betaPDFReal_pos hx'.1 hx'.2 hc hd)).mp (by linarith)

theorem F_interior {n : ℕ} {q y : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (-1 : ℝ) n) : F n q y ∈ Ioo (0 : ℝ) 1 :=
  beta_interior (by linarith [hy.1]) (sub_pos.mpr hy.2) hq

theorem F_strict (n : ℕ) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (F n q) (Icc (-1 : ℝ) n) := by
  intro x hx y hy h
  rcases hx.1.eq_or_lt with e|a
  · rw [← e, F_bot]
    rcases hy.2.eq_or_lt with f|b
    · rw [f,F_top]; exact zero_lt_one
    exact (F_interior hq ⟨e.trans_lt h,b⟩).1
  rcases hy.2.eq_or_lt with e|b
  · rw [e,F_top]
    exact (F_interior hq ⟨a,h.trans_eq e⟩).2
  exact beta_strict (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) hq

theorem rank_F {n : ℕ} {q y : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) n) : rank n q (F n q y) = y :=
  (F_strict n hq).injOn.leftInvOn_invFunOn hy

end Critical
