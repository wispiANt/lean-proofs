module

public import SingleTest

@[expose] public section

/-! Endpoint bounds for the conditional index-zero term in the finite range.
All integrals are shifted by the proposed upper bound on the average. -/
open MeasureTheory Set
noncomputable section
namespace TwoColours.Zero

variable {r : ℕ} {C : Clock r} {R dh dy m : ℝ → ℝ} {z : Prices}

/-- The last endpoint p remains fixed when splitting the integral. -/
def integrand (C : Clock r) (dh m : ℝ → ℝ) (p t v : ℝ) :=
  (singleM C m 0 v - (p-v)*singleT C dh m 0 v) * mu C m v - t * mu C m v

def cost (C : Clock r) (dh m : ℝ → ℝ) (p t a b : ℝ) :=
  ∫ v in Icc a b, integrand C dh m p t v

structure Context (C : Clock r) (R : ℝ → ℝ) (z : Prices) (dh dy m : ℝ → ℝ) : Prop where
  rank : 2 ≤ r
  smooth : SmoothClock C dh dy m
  shape : Shape C R z
  cut : ∀ p ∈ Ioo (0:ℝ) 1, z 0 p = 1-C.h 0

/-- A row encloses the density between d and D. M is an upper bound,
T a nonnegative lower bound. The proposed conditional ceiling is U. -/
structure Row where
  a : ℝ
  b : ℝ
  d : ℝ
  D : ℝ
  M : ℝ
  T : ℝ
  U : ℝ

structure Covers (C : Clock r) (dh m : ℝ → ℝ) (w : Row) : Prop where
  pos : 0 < w.a
  ord : w.a ≤ w.b
  top : w.b < 1
  nn : 0 ≤ w.T
  data : ∀ v ∈ Ioo w.a w.b, mu C m v ∈ Icc w.d w.D ∧
    singleM C m 0 v ≤ w.M ∧ w.T ≤ singleT C dh m 0 v

/-- The reference price u is subtracted before taking the upper bound
on the signed numerator. e is a lower bound on the final endpoint p. -/
def Row.slope (w : Row) (e u t : ℝ) :=
  let g := w.M-u-max 0 (e-w.b)*w.T
  max (g*w.d) (g*w.D) - (t-u)*w.d

def Row.increment (w : Row) (e u t : ℝ) := w.slope e u t * (w.b-w.a)

variable (h : Context C R z dh dy m) {l a b p t e u : ℝ}
include h

lemma base_int (hl : 0 < l) (hlp : l ≤ p) (hp : p < 1) :
    IntegrableOn (fun v => (singleM C m 0 v - (p-v)*singleT C dh m 0 v) * mu C m v)
      (Icc l p) := by
  have hj : 0 < r-1 := by have := h.rank; omega
  have hp' : p ∈ Ioo (0:ℝ) 1 := ⟨hl.trans_le hlp,hp⟩
  refine Integrable.congr (h.shape.kernel_int h.smooth hj le_rfl hl hp') ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
  have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hl.trans_le hv.1,hv.2.trans_lt hp⟩
  have he := h.smooth.single_eq (R := R) (z := z) (p := p) hj hv'
  have hs := pow_le_pow_left₀ (survival_nn C (Ioo_subset_Icc_self hv'))
    (sub_le_sub_left (C.hm (by simp) (Ioo_subset_Icc_self hv') hv'.1.le) 1) (r-1-0)
  rw [h.cut p hp',ite_eq_right (not_lt.mpr hs),Nat.choose_zero_right,Nat.cast_one,one_mul] at he
  rw [he,singleD]
  simp only [singleW,pow_zero,pow_one,Nat.zero_add]
  ring

lemma integrable (hl : 0 < l) (hlp : l ≤ p) (hp : p < 1) (t : ℝ) :
    IntegrableOn (integrand C dh m p t) (Icc l p) :=
  (base_int h hl hlp hp).sub' ((h.smooth.mass hl hlp hp).1.const_mul t)

lemma split (hl : 0 < l) (hla : l ≤ a) (hap : a ≤ p) (hp : p < 1) (t : ℝ) :
    cost C dh m p t l p = cost C dh m p t l a + cost C dh m p t a p := by
  have hi := integrable h hl (hla.trans hap) hp t
  have h₁ := hi.mono_set (Icc_subset_Icc_right hap)
  have h₂ := hi.mono_set (Icc_subset_Icc_left hla)
  unfold cost
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (hla.trans hap), ← intervalIntegral.integral_of_le hla,
      ← intervalIntegral.integral_of_le hap]
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hla).mpr h₁)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hap).mpr h₂)).symm

lemma average (hl : 0 < l) (hlp : l ≤ p) (hp : p < 1) (ht : 0 ≤ t)
    (hb : cost C dh m p t l p ≤ 0) : zeroCost C dh m l p ≤ t := by
  rcases hlp.eq_or_lt with he|he
  · simp [zeroCost,he,ht]
  have hd := sub_pos.mpr (C.decreasing ⟨hl,he.trans hp⟩ ⟨hl.trans he,hp⟩ he)
  obtain ⟨hi,hi'⟩ := h.smooth.mass hl hlp hp
  unfold cost integrand at hb
  rw [integral_sub (base_int h hl hlp hp) (hi.const_mul t),integral_const_mul,hi'] at hb
  exact (div_le_iff₀ hd).mpr (sub_nonpos.mp hb)

lemma point (hv : a ∈ Ioo (0:ℝ) 1) (hap : a ≤ p)
    (hm : singleM C m 0 a ≤ t) : integrand C dh m p t a ≤ 0 := by
  exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right
    ((sub_le_self _ (mul_nonneg (sub_nonneg.mpr hap) (h.smooth.t_nn 0 hv))).trans hm)
    (h.smooth.mu_pos hv).le)

lemma nonpos (ha : 0 < a) (_hab : a ≤ b) (hbp : b ≤ p) (hp : p < 1)
    (hm : ∀ v ∈ Ioo a b, singleM C m 0 v ≤ t) : cost C dh m p t a b ≤ 0 := by
  unfold cost
  apply integral_nonpos_of_ae
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  exact point h ⟨ha.trans hv.1,hv.2.trans (hbp.trans_lt hp)⟩ (hv.2.le.trans hbp) (hm v hv)

variable {w : Row}

lemma slope_bound (hw : Covers C dh m w) (hu : u ≤ t)
    (he : e ≤ p) {v : ℝ} (hv : v ∈ Ioo w.a w.b) (hvp : v ≤ p) :
    integrand C dh m p t v ≤ w.slope e u t := by
  obtain ⟨hd,hm,ht⟩ := hw.data v hv
  have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hw.pos.trans hv.1,hv.2.trans hw.top⟩
  have hgap : max 0 (e-w.b) ≤ p-v := max_le (sub_nonneg.mpr hvp)
    (sub_le_sub he hv.2.le)
  have hs := mul_le_mul hgap ht hw.nn (sub_nonneg.mpr hvp)
  let g := w.M-u-max 0 (e-w.b)*w.T
  have hmax : g*mu C m v ≤ max (g*w.d) (g*w.D) := by
    rcases le_total 0 g with hg|hg
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hd.2 hg)
    exact le_max_of_le_left (mul_le_mul_of_nonpos_left hd.1 hg)
  have hg : singleM C m 0 v-(p-v)*singleT C dh m 0 v-u ≤ g := by
    unfold g
    linarith only [hs,hm]
  unfold integrand
  change _ ≤ max (g*w.d) (g*w.D) - (t-u)*w.d
  linarith only [hmax,mul_le_mul_of_nonneg_right hg (h.smooth.mu_pos hv').le,
    mul_le_mul_of_nonneg_left hd.1 (sub_nonneg.mpr hu)]

lemma cell (hw : Covers C dh m w) (hu : u ≤ t) (he : e ≤ p) (hp : p < 1)
    (ha : w.a ≤ a) (hab : a ≤ b) (hb : b ≤ w.b) (hbp : b ≤ p) :
    cost C dh m p t a b ≤ w.slope e u t * (b-a) := by
  have hi := (integrable h (hw.pos.trans_le ha) (hab.trans hbp) hp t).mono_set
    (Icc_subset_Icc_right hbp)
  have hc : IntegrableOn (fun _ : ℝ => w.slope e u t) (Icc a b) :=
    integrableOn_const measure_Icc_lt_top.ne
  have heq : (∫ _ in Icc a b, w.slope e u t) = w.slope e u t * (b-a) := by
    rw [integral_Icc_eq_integral_Ioc,setIntegral_const,smul_eq_mul,
      Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hab),mul_comm]
  rw [← heq]
  apply integral_mono_ae hi hc
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  exact slope_bound h hw hu he ⟨ha.trans_lt hv.1,hv.2.trans_le hb⟩ (hv.2.le.trans hbp)

lemma partial_cell (hw : Covers C dh m w) (hu : u ≤ t) (he : e ≤ p) (hp : p < 1)
    (ha : w.a ≤ a) (hab : a ≤ b) (hb : b ≤ w.b) (hbp : b ≤ p) :
    cost C dh m p t a b ≤ max 0 (w.increment e u t) := by
  refine (cell h hw hu he hp ha hab hb hbp).trans ?_
  rcases le_total 0 (w.slope e u t) with hg|hg
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_left (sub_le_sub hb ha) hg)
  exact le_max_of_le_left (mul_nonpos_of_nonpos_of_nonneg hg (sub_nonneg.mpr hab))

end TwoColours.Zero
