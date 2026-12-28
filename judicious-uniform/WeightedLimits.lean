module

public import CorrectedDensity

@[expose] public section

open MeasureTheory Set TwoColours Finset
noncomputable section
namespace AllColours

def mult (r d i : ℕ) : ℝ := ((r-1-d).choose i : ℝ) * d

def charge {r : ℕ} (C : Clock r) (d : ℕ) (f : ℝ → ℝ → ℝ) (p v : ℝ) :=
  2^r * C.h v^(r-1-d) * f p v

def JointBound {r : ℕ} (C : Clock r) (d i : ℕ) (f : ℝ → ℝ → ℝ)
    (H : Prices) (B : ℝ) :=
  ∀ l p p' : ℝ, 0 < l → l ≤ p → p < 1 → l ≤ p' → p' < 1 →
    mult r d i * ((∫ v in Icc l p, charge C d f p v) / (C.corrected l - C.corrected p) +
      C.lateRate (division H d (d+i)) d p') ≤ B

theorem limits_of_joint {r : ℕ} {C : Clock r} {f : ℕ → ℝ → ℝ → ℝ}
    {H : Prices} {cap : ℝ} (B : ℕ → ℕ → ℝ)
    (reg : ∀ j < r-1, Valid (f j))
    (nn : ∀ k, 1 ≤ k → k ≤ r-1 → ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ H k p)
    (pair : ∀ d, 1 ≤ d → d ≤ r-1 → ∀ i ≤ r-1-d,
      JointBound C d i (f (d+i-1)) H (B d i))
    (tot : ∀ d, 1 ≤ d → d ≤ r-1 → (∑ i ∈ range (r-1-d+1), B d i) ≤ cap) :
    ∃ q, Limits C (fun j => tailCost (f j)) H q cap := by
  let q := fun d k => B d (k-d) / mult r d (k-d)
  refine ⟨q,fun j hj => (reg j hj).regular,nn,?_,?_⟩
  · intro j hj d hd hle l p p' hl hlp hp hl' hp'
    rw [(reg j hj).corrected_density hp C d hl.le]
    let i := j+1-d
    have hi : i ≤ r-1-d := by omega
    have hm : 0 < mult r d i := mul_pos (by exact_mod_cast Nat.choose_pos hi)
      (by exact_mod_cast hd)
    apply (le_div_iff₀ hm).mpr
    rw [mul_comm]
    have h := pair d hd (by omega) i hi l p p' hl hlp hp.2 hl' hp'.2
    rw [show d+i = j+1 by omega,Nat.add_sub_cancel] at h
    exact h
  · intro d hd ht
    refine (sum_le_sum fun i hi => ?_).trans (tot d hd ht)
    have hle : i ≤ r-1-d := by simpa using mem_range.mp hi
    have hm : 0 < mult r d i := mul_pos (by exact_mod_cast Nat.choose_pos hle)
      (by exact_mod_cast hd)
    unfold q
    rw [Nat.add_sub_cancel_left,← mul_assoc]
    exact le_of_eq (mul_div_cancel₀ _ hm.ne')

/-- Pointwise specialization for the large ranks. The mass is the
negative derivative of the corrected denominator. -/
structure Mass {r : ℕ} (C : Clock r) (m : ℝ → ℝ) : Prop where
  der : ∀ v ∈ Ioo (0:ℝ) 1, HasDerivWithinAt (fun x => -C.corrected x) (m v) (Ioi v) v
  nn : ∀ v ∈ Ioo (0:ℝ) 1, 0 ≤ m v

lemma Mass.interval {r : ℕ} {C : Clock r} {m : ℝ → ℝ} (h : Mass C m)
    {l p : ℝ} (hl : 0 < l) (hle : l ≤ p) (hp : p < 1) :
    IntegrableOn m (Icc l p) ∧ (∫ v in Icc l p, m v) = C.corrected l-C.corrected p := by
  have hs : Icc l p ⊆ Ioo (0:ℝ) 1 := fun _ hv => ⟨hl.trans_le hv.1,hv.2.trans_lt hp⟩
  have hc : ContinuousOn (fun b => -C.corrected b) (Icc l p) :=
    ((continuousOn_const.div (C.bc.mono (hs.trans Ioo_subset_Ico_self))
      (fun _ hv => (C.bpos (hs hv)).ne')).sub
      ((C.hc.mono (hs.trans Ioo_subset_Icc_self)).pow (r-1))).neg
  have hd := fun v (hv : v ∈ Ioo l p) => h.der v (hs (Ioo_subset_Icc_self hv))
  have hi : IntegrableOn m (Icc l p) := by
    rw [IntegrableOn,← restrict_Ioc_eq_restrict_Icc]
    exact intervalIntegral.integrableOn_deriv_right_of_nonneg hc hd
      (fun _ hv => h.nn _ (hs (Ioo_subset_Icc_self hv)))
  refine ⟨hi,?_⟩
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hle hc hd
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr hi)]
  ring

theorem joint_of_pointwise {r d i : ℕ} {C : Clock r} {m : ℝ → ℝ} (h : Mass C m)
    {f : ℝ → ℝ → ℝ} (hf : Valid f) {A B : ℝ} (ha : 0 ≤ A) {H : Prices}
    (early : ∀ p ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo 0 p,
      mult r d i * charge C d f p v ≤ A * m v)
    (late : ∀ p ∈ Ioo (0:ℝ) 1, mult r d i * C.lateRate (division H d (d+i)) d p ≤ B) :
    JointBound C d i f H (A+B) := by
  intro l p p' hl hle hp hl' hp'
  rw [mul_add]
  refine add_le_add ?_ (late _ ⟨hl.trans_le hl',hp'⟩)
  rcases hle.eq_or_lt with rfl | hlt
  · simpa using ha
  have hp0 : p ∈ Ioo (0:ℝ) 1 := ⟨hl.trans hlt,hp⟩
  have pos := sub_pos.mpr (C.corrected_decreasing ⟨hl,hlt.trans hp⟩ hp0 hlt)
  have hs : Icc l p ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hl.le hp.le
  have hc : ContinuousOn (fun v => 2^r * C.h v^(r-1-d)) (Icc l p) :=
    continuousOn_const.mul ((C.hc.mono hs).pow _)
  have hi : IntegrableOn (charge C d f p) (Icc l p) :=
    IntegrableOn.continuousOn_mul hc ((hf.int _ hp0).mono_set
      (Icc_subset_Icc hl.le le_rfl)) isCompact_Icc
  obtain ⟨hm,eq⟩ := h.interval hl hlt.le hp
  rw [← mul_div_assoc,div_le_iff₀ pos,← eq,← integral_const_mul,← integral_const_mul]
  apply integral_mono_ae (hi.const_mul _) (hm.const_mul _)
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  exact early _ hp0 v ⟨hl.trans hv.1,hv.2⟩

end AllColours
