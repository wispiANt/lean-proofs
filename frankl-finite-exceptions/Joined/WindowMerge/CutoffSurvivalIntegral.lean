module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Joined.WindowMerge.CutoffTailMoment

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace WindowMerge

/-- Integration of the one-sided square-root survival bound in §14.1. -/
theorem one_sided_survival_integral (A : ℝ → ℝ) (s p : ℝ)
    (hs : 0 < s) (hp : 2 < p) (hA : Measurable A) (hA0 : ∀ x, 0 ≤ A x)
    (hbounded : ∀ x > 0, A x ≤ 1)
    (htail : ∀ x > 0, x^p * (A x)^2 ≤ s^p) :
    (∫ x in Ioi 0, A x) ≤ (1 + 2/(p-2))*s := by
  let q : ℝ := p/2
  have hq : -q < -1 := by dsimp [q]; linarith
  have hdis : Disjoint (Ioc 0 s) (Ioi s) := Set.disjoint_left.mpr fun _ hx hy =>
    not_lt_of_ge hx.2 hy
  have hunion : Ioc 0 s ∪ Ioi s = Ioi (0 : ℝ) := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact hx.1
      · exact hs.trans hx
    · intro hx
      rcases le_or_gt x s with h | h
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr h
  have hone : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 s) := by
    apply integrableOn_const
    · rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
    · simp
  have hleft : IntegrableOn A (Ioc 0 s) :=
    hone.mono' hA.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hA0 x)]
        exact hbounded x hx.1))
  have hsm : (∫ x in Ioc 0 s, A x) ≤ s := calc
    _ ≤ ∫ _ in Ioc 0 s, (1 : ℝ) :=
      setIntegral_mono_on hleft hone measurableSet_Ioc (fun x hx => hbounded x hx.1)
    _ = _ := by simp [integral_const, Measure.real, Real.volume_Ioc, hs.le]
  have hpow : IntegrableOn (fun x : ℝ => s^q * x^(-q)) (Ioi s) :=
    (integrableOn_Ioi_rpow_of_lt hq hs).const_mul _
  have hpt (x : ℝ) (hx : x ∈ Ioi s) : A x ≤ s^q * x^(-q) := by
    have hx0 : 0 < x := hs.trans hx
    have hxq : 0 < x^q := Real.rpow_pos_of_pos hx0 _
    have hx2 : (x^q)^2 = x^p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      congr 1
      dsimp [q]
      ring
    have hs2 : (s^q)^2 = s^p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
      congr 1
      dsimp [q]
      ring
    have hb := htail x hx0
    rw [← hx2, ← hs2, ← mul_pow] at hb
    have hb' : x^q*A x ≤ s^q := by
      apply le_of_not_gt
      intro hg
      exact (not_lt_of_ge hb) (sq_lt_sq' (by
        have hspos := Real.rpow_pos_of_pos hs q
        linarith) hg)
    rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ hxq).mpr (by rwa [mul_comm])
  have hright : IntegrableOn A (Ioi s) :=
    hpow.mono' hA.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hA0 x)]
        exact hpt x hx))
  have hlg : (∫ x in Ioi s, A x) ≤ (2/(p-2))*s := calc
    _ ≤ ∫ x in Ioi s, s^q * x^(-q) :=
      setIntegral_mono_on hright hpow measurableSet_Ioi hpt
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt hq hs]
      have hq' : -q + 1 ≠ 0 := by linarith
      have hp' : p - 2 ≠ 0 := by linarith
      rw [← mul_div_assoc, mul_neg, ← Real.rpow_add hs]
      rw [show q+(-q+1) = 1 by ring, Real.rpow_one]
      apply (div_eq_iff hq').2
      dsimp [q]
      field_simp [hp']
      ring
  rw [← hunion, setIntegral_union hdis measurableSet_Ioi hleft hright]
  linarith [hsm, hlg, show (1 + 2/(p-2))*s = s+(2/(p-2))*s by ring]

/-- The square-root survival integral on the two sides of the cutoff center
is linear in the centered p-norm. This is the survival variance scale
used in the split-mean estimate. -/
theorem cutoff_sqrt_survival_integral {α : Type*} [Fintype α]
    (w X : α → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (m s p : ℝ) (hs : 0 ≤ s) (hp : 2 < p)
    (hM : ∑ i, w i * |X i-m|^p ≤ s^p) :
    (∫ x in Ioi 0, Real.sqrt (cutoffTail w X (m+x)*(1-cutoffTail w X (m+x)))) +
    (∫ x in Ioi 0, Real.sqrt (cutoffTail w X (m-x)*(1-cutoffTail w X (m-x)))) ≤
      (2 + 4/(p-2))*s := by
  let A (z : ℝ) := Real.sqrt (cutoffTail w X z*(1-cutoffTail w X z))
  have ht0 (z : ℝ) : 0 ≤ cutoffTail w X z := by
    unfold cutoffTail
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (by split <;> norm_num)
  have ht1 (z : ℝ) : cutoffTail w X z ≤ 1 := calc
    _ ≤ ∑ i, w i := by
      unfold cutoffTail
      apply Finset.sum_le_sum
      intro i _
      split <;> simp [hw i]
    _ = 1 := hn
  have ht : Measurable (cutoffTail w X) := by
    unfold cutoffTail
    apply Finset.measurable_sum
    intro i _
    have he : (fun z : ℝ => w i*(if z ≤ X i then 1 else 0)) =
        (Set.Iic (X i)).indicator (fun _ => w i) := by
      funext z
      by_cases hz : z ≤ X i <;> simp [hz]
    rw [he]
    exact measurable_const.indicator measurableSet_Iic
  have hA : Measurable A := Real.continuous_sqrt.measurable.comp (ht.mul (measurable_const.sub ht))
  have hA0 (z : ℝ) : 0 ≤ A z := Real.sqrt_nonneg _
  have hA1 (z : ℝ) : A z ≤ 1 := calc
    _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by
      nlinarith [sq_nonneg (cutoffTail w X z-1/2)])
    _ = 1 := Real.sqrt_one
  have hAp (z : ℝ) : (A z)^2 = cutoffTail w X z*(1-cutoffTail w X z) :=
    Real.sq_sqrt (mul_nonneg (ht0 z) (sub_nonneg.mpr (ht1 z)))
  by_cases hsz : s = 0
  · have hzero (z : ℝ) (hz : z ≠ m) : A z = 0 := by
      have h := (cutoff_tail_moment w X hw hn m z p (by linarith)).trans hM
      rw [hsz, Real.zero_rpow (by linarith : p ≠ 0), ← hAp] at h
      have hpos : 0 < |z-m|^p := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hz)) _
      have hsq : (A z)^2 ≤ 0 := nonpos_of_mul_nonpos_right h hpos
      by_contra hne
      exact (not_lt_of_ge hsq) (sq_pos_of_ne_zero hne)
    have hz₁ : (∫ x in Ioi (0 : ℝ), A (m+x)) = 0 := by
      calc
        _ = ∫ _ : ℝ in Ioi 0, (0 : ℝ) :=
          setIntegral_congr_fun measurableSet_Ioi (fun x hx => hzero _ (by
            have : 0 < x := hx
            linarith))
        _ = 0 := by simp
    have hz₂ : (∫ x in Ioi (0 : ℝ), A (m-x)) = 0 := by
      calc
        _ = ∫ _ : ℝ in Ioi 0, (0 : ℝ) :=
          setIntegral_congr_fun measurableSet_Ioi (fun x hx => hzero _ (by
            have : 0 < x := hx
            linarith))
        _ = 0 := by simp
    change (∫ x in Ioi 0, A (m+x)) + (∫ x in Ioi 0, A (m-x)) ≤ _
    simp [hz₁, hz₂, hsz]
  have hs : 0 < s := lt_of_le_of_ne hs (Ne.symm hsz)
  have hplus := one_sided_survival_integral (fun x => A (m+x)) s p hs hp
    (hA.comp (measurable_const.add measurable_id)) (fun x => hA0 _) (fun x _ => hA1 _) (by
      intro x hx
      rw [hAp]
      have hb := cutoff_tail_moment w X hw hn m (m+x) p (by linarith)
      rw [show m+x-m = x by ring, abs_of_pos hx] at hb
      exact hb.trans hM)
  have hminus := one_sided_survival_integral (fun x => A (m-x)) s p hs hp
    (hA.comp (measurable_const.sub measurable_id)) (fun x => hA0 _) (fun x _ => hA1 _) (by
      intro x hx
      rw [hAp]
      have hb := cutoff_tail_moment w X hw hn m (m-x) p (by linarith)
      rw [show m-x-m = -x by ring, abs_neg, abs_of_pos hx] at hb
      exact hb.trans hM)
  change (∫ x in Ioi 0, A (m+x)) + (∫ x in Ioi 0, A (m-x)) ≤ _
  linarith [show (2 + 4/(p-2))*s = 2*((1 + 2/(p-2))*s) by ring]

end WindowMerge
