module

public import EntropyTest

@[expose] public section

open Set MeasureTheory intervalIntegral
noncomputable section
namespace TwoColours

lemma rise {a b : ℝ} {g f : ℝ → ℝ} (hab : a < b)
    (hc : ContinuousOn g (Icc a b))
    (hd : ∀ v ∈ Ioo a b, HasDerivWithinAt g (f v) (Ioi v) v)
    (hp : ∀ v ∈ Ioo a b, 0 < f v) : g a < g b := by
  have hi := integrableOn_deriv_right_of_nonneg hc hd (fun v hv => (hp _ hv).le)
  have he := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr hi
  have h := intervalIntegral_pos_of_pos_on he hp hab
  rw [integral_eq_sub_of_hasDeriv_right_of_le hab.le hc hd he] at h
  exact sub_pos.mp h

lemma fall {a b : ℝ} {g f : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn g (Icc a b))
    (hd : ∀ v ∈ Ioo a b, HasDerivWithinAt g (f v) (Ioi v) v)
    (hp : ∀ v ∈ Ioo a b, f v ≤ 0) : g b ≤ g a := by
  have hd' (v) (hv : v ∈ Ioo a b) := (hd v hv).neg
  have hi := integrableOn_deriv_right_of_nonneg hc.neg hd' (fun v hv => neg_nonneg.mpr (hp _ hv))
  have he := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hi
  have hn : 0 ≤ ∫ v in a..b, -f v := by
    rw [integral_of_le hab,← restrict_Ioo_eq_restrict_Ioc]
    exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioo).mono
      (fun v hv => neg_nonneg.mpr (hp _ hv)))
  rw [integral_eq_sub_of_hasDeriv_right_of_le hab hc.neg hd' he] at hn
  simpa using sub_nonneg.mp hn

/-- Local data for Section 7. Only right derivatives are needed at
the interior joins. β is allowed to have a pole at zero. -/
structure ClockData (r : ℕ) where
  h : ℝ → ℝ
  τ : ℝ → ℝ
  dh : ℝ → ℝ
  m : ℝ → ℝ
  hc : ContinuousOn h (Icc 0 1)
  tc : ContinuousOn τ (Ico 0 1)
  h0 : 0 < h 0
  h1 : h 1 = 1
  budget : ∀ v ∈ Ico (0:ℝ) 1, τ v ∈ Ioc (0:ℝ) 1
  slope : ∀ v ∈ Ioo (0:ℝ) 1, HasDerivWithinAt h (dh v) (Ioi v) v
  speed : ∀ v ∈ Ioo (0:ℝ) 1, 0 < dh v
  growth : ∀ v ∈ Ioo (0:ℝ) 1, 0 < m v
  above : ∀ v ∈ Ioo (0:ℝ) 1, v ≤ h v
  upper : ∀ v ∈ Ioo (0:ℝ) 1, dh v*(1-v) ≤ 1-h v
  beta : ∀ v ∈ Ioo (0:ℝ) 1,
    let B := fun x => x^r / (τ x*h x^(r-1))
    HasDerivWithinAt (fun x => -(1/B x)) (m v*(1/B v)/v) (Ioi v) v

namespace ClockData
variable {r : ℕ} (D : ClockData r)

def B (x : ℝ) := x^r / (D.τ x*D.h x^(r-1))
def y (x : ℝ) := (D.h x-x)/(1-x)
def dy (x : ℝ) := ((D.dh x-1)*(1-x) + (D.h x-x))/(1-x)^2

lemma strict : StrictMonoOn D.h (Icc 0 1) := by
  intro a ha b hb hab
  have hs : Ioo a b ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo ha.1 hb.2
  exact rise hab (D.hc.mono (Icc_subset_Icc ha.1 hb.2))
    (fun v hv => D.slope v (hs hv)) (fun v hv => D.speed v (hs hv))

lemma positive {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : 0 < D.h v :=
  D.h0.trans_le (D.strict.monotoneOn (by simp) hv hv.1)

lemma y_deriv {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt D.y (D.dy v) (Ioi v) v := by
  have hi := hasDerivWithinAt_id v (Ioi v)
  refine (((D.slope v hv).sub hi).div (hi.const_sub 1) (sub_pos.mpr hv.2).ne').congr_deriv ?_
  simp only [id_eq,Pi.sub_apply,dy]
  ring

lemma anti : AntitoneOn D.y (Ico 0 1) := by
  intro a ha b hb hab
  have hs : Ioo a b ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo ha.1 hb.2.le
  have hc : ContinuousOn D.y (Icc a b) :=
    ((D.hc.mono (Icc_subset_Icc ha.1 hb.2.le)).sub continuousOn_id).div
      (continuousOn_const.sub continuousOn_id) (fun _ hv => (sub_pos.mpr (hv.2.trans_lt hb.2)).ne')
  refine fall hab hc (fun _ hv => D.y_deriv (hs hv)) ?_
  intro v hv
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [D.upper v (hs hv)]) (sq_nonneg _)

lemma bpos {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) : 0 < D.B v := by
  have := D.positive (Ioo_subset_Icc_self hv)
  have := (D.budget v (Ioo_subset_Ico_self hv)).1
  have := hv.1
  unfold B
  positivity

lemma bc : ContinuousOn D.B (Ico 0 1) := by
  refine (continuousOn_id.pow r).div
    (D.tc.mul ((D.hc.mono Ico_subset_Icc_self).pow (r-1))) ?_
  intro x hx
  exact mul_ne_zero (D.budget x hx).1.ne'
    (pow_ne_zero _ (D.positive (Ico_subset_Icc_self hx)).ne')

lemma bm (hr : 1 ≤ r) : StrictMonoOn D.B (Ico 0 1) := by
  intro a ha b hb hab
  have hb' : b ∈ Ioo (0:ℝ) 1 := ⟨ha.1.trans_lt hab,hb.2⟩
  rcases ha.1.eq_or_lt with he|he
  · rw [← he]
    simpa [B,zero_pow (show r ≠ 0 by omega)] using D.bpos hb'
  have hs : Icc a b ⊆ Ioo (0:ℝ) 1 := fun _ h => ⟨he.trans_le h.1,h.2.trans_lt hb.2⟩
  have hc : ContinuousOn (fun v => -(1/D.B v)) (Icc a b) :=
    (continuousOn_const.div (D.bc.mono (hs.trans Ioo_subset_Ico_self))
      (fun _ h => (D.bpos (hs h)).ne')).neg
  have hd (v) (hv : v ∈ Ioo a b) := D.beta v (hs (Ioo_subset_Icc_self hv))
  have hp (v) (hv : v ∈ Ioo a b) : 0 < D.m v*(1/D.B v)/v :=
    let h := hs (Ioo_subset_Icc_self hv)
    div_pos (mul_pos (D.growth v h) (one_div_pos.mpr (D.bpos h))) h.1
  have h := rise hab hc hd hp
  exact (one_div_lt_one_div (D.bpos hb') (D.bpos ⟨he,ha.2⟩)).mp
    (neg_lt_neg_iff.mp h)

def clock (hr : 1 ≤ r) : Clock r where
  h := D.h
  B := D.B
  τ := D.τ
  hc := D.hc
  bc := D.bc
  hm := D.strict.monotoneOn
  bm := D.bm hr
  h0 := D.h0
  h1 := D.h1
  b0 := by simp [B,zero_pow (show r ≠ 0 by omega)]
  above := D.above
  budget := fun v hv => D.budget v (Ioo_subset_Ico_self hv)
  scale := fun _ _ => rfl

theorem smooth (hr : 1 ≤ r) : SmoothClock (D.clock hr) D.dh D.dy D.m :=
  ⟨D.slope,fun _ hv => D.y_deriv hv,D.growth,D.beta⟩

end ClockData
end TwoColours
