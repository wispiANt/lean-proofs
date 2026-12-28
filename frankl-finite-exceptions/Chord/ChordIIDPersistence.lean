module

public import Chord.ChordQuantile
public import Chord.ChordPersistenceSlope
public import Chord.RoundingVariance
public import Chord.QuotaMoment
public import Chord.Perturbation
public import Chord.BernoulliQuota

@[expose] public section

/-! Local downward persistence at a non-Bernoulli extremizer. -/

open MeasureTheory Set Filter
open scoped unitInterval ProbabilityTheory Topology

namespace Chord

noncomputable def binomialChord {n k : ℕ} (hk : k < n) (f p : ℝ) : ℝ :=
  (1-f)*binQuantile (show k < n+1 by omega) p+f*binQuantile (show k+1 < n+1 by omega) p

theorem hasDerivAt_binomialChord {n k : ℕ} (hk : k < n) (f : ℝ) {p : ℝ}
    (hp : p ∈ Ioo 0 1) :
    let u := binQuantile (show k < n+1 by omega) p
    let v := binQuantile (show k+1 < n+1 by omega) p
    HasDerivAt (binomialChord hk f)
      (-((1-f)/quotaSlope n k u+f/quotaSlope n (k+1) v)) p := by
  have h₁ := (hasDerivAt_binQuantile hk.le hp).const_mul (1-f)
  have h₂ := (hasDerivAt_binQuantile (show k+1 ≤ n by omega) hp).const_mul f
  convert h₁.add h₂ using 1
  · rfl
  · simp only [div_eq_mul_inv,one_mul]
    ring

theorem binQuantile_lt_next {n k : ℕ} (hk : k < n) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    binQuantile (show k < n+1 by omega) p < binQuantile (show k+1 < n+1 by omega) p := by
  let u := binQuantile (show k < n+1 by omega) p
  let v := binQuantile (show k+1 < n+1 by omega) p
  have hd : (0 : ℝ) < (n+1 : ℕ) := by positivity
  have hu := binQuantile_spec (show k < n+1 by omega) hp
  have hv := binQuantile_spec (show k+1 < n+1 by omega) hp
  have ha : 0 < u/(n+1 : ℕ) := div_pos hu.1.1 hd
  have hb : u/(n+1 : ℕ) < 1 := (div_lt_one hd).mpr hu.1.2
  have hpos : 0 < ((n+1).choose (k+1) : ℝ) * (u/(n+1 : ℕ))^(k+1) *
      (1-u/(n+1 : ℕ))^(n+1-(k+1)) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (pow_pos ha _))
      (pow_pos (sub_pos.mpr hb) _)
  have hstep : p < binCDF (n+1) (k+1) (u/(n+1 : ℕ)) := by
    conv_rhs =>
      unfold binCDF
      rw [Finset.sum_range_succ (n := k+1)]
    change p < binCDF (n+1) k (u/(n+1 : ℕ)) + _
    rw [hu.2]
    exact lt_add_of_pos_right _ hpos
  by_contra! h
  have hm := (binCDF_total_strictAntiOn (show k+1 < n+1 by omega)).antitoneOn
    (Ioo_subset_Icc_self hv.1) (Ioo_subset_Icc_self hu.1) h
  rw [hv.2] at hm
  exact hstep.not_ge hm

theorem iid_chord_inverse_slope_lt {n k : ℕ} (hk : k < n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {m : I} {b f L : ℝ}
    (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1) (hm : (∫ y, y ∂μ) = m)
    (hm₀ : 0 < (m : ℝ)) (hm₁ : (m : ℝ) < 1) (hb : b = k+f)
    (hf : f ∈ Ico 0 1) (hbelow : b < (n+1 : ℕ)*(m : ℝ))
    (hnon : ¬ ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ))
    (hcontact : ∀ᵐ y ∂μ, iidLowerTail n μ (b-y) = iidLowerTail (n+1) μ b-L*(y-(m : ℝ)))
    (hp : iidLowerTail (n+1) μ b ∈ Ioo 0 1)
    (hku : (k : ℝ) ≤ binQuantile (show k < n+1 by omega) (iidLowerTail (n+1) μ b))
    (hchord : binomialChord hk f (iidLowerTail (n+1) μ b) ≤ (n+1 : ℕ)*(m : ℝ)) :
    1/L < -deriv (binomialChord hk f) (iidLowerTail (n+1) μ b) := by
  let d := n+1
  let p := iidLowerTail d μ b
  let u := binQuantile (show k < n+1 by omega) p
  let v := binQuantile (show k+1 < n+1 by omega) p
  let x := (d : ℝ)*(m : ℝ)
  let V := (d : ℝ)*(∫ y, (y-(m : ℝ))^2 ∂μ)
  have hd : (0 : ℝ) < d := by dsimp [d]; positivity
  have hxm : x/(d : ℝ) = m := mul_div_cancel_left₀ _ hd.ne'
  have hu := binQuantile_spec (show k < n+1 by omega) hp
  have hv := binQuantile_spec (show k+1 < n+1 by omega) hp
  have huv : u < v := binQuantile_lt_next hk hp
  have hux : u ≤ x := by
    have h := mul_nonneg hf.1 (sub_nonneg.mpr huv.le)
    change (1-f)*u+f*v ≤ x at hchord
    nlinarith only [hchord,h]
  have hxd : x < d := by simpa only [x,mul_one] using mul_lt_mul_of_pos_left hm₁ hd
  have hx₀ : x ∈ Icc (0 : ℝ) (d : ℝ) := ⟨(hu.1.1.trans_le hux).le,hxd.le⟩
  have hdef := sub_nonneg.mpr (hb ▸ hbelow.le)
  have hcut : (Bin(ℝ,d,m)).real (Iic (k : ℝ)) = binCDF d k (x/d) := by
    rw [hxm]
    exact lowerTail_binomial (show k ≤ d by dsimp [d]; omega) m le_rfl (lt_add_one _)
  have hslope : quotaSlope n k x = binomialSlope n k m := by unfold quotaSlope; rw [hxm]
  have hvariance : quotaVariance d x = (d : ℝ)*((m : ℝ)*(1-(m : ℝ))) := by
    unfold quotaVariance
    rw [hxm]
    dsimp [x]
    ring
  have hQ : 0 ≤ quotaGap n k p x := by
    have h := (binCDF_total_strictAntiOn (show k < d by dsimp [d]; omega)).antitoneOn
      (Ioo_subset_Icc_self hu.1) hx₀ hux
    rw [hu.2] at h
    exact sub_nonneg.mpr h
  obtain ⟨hL,hVar⟩ := quota_slope_and_variance_pos μ hμ hm hbelow hp.1 hcontact
  have hV : 0 < V := mul_pos hd hVar
  obtain ⟨h₁,h₂,h₃⟩ := iid_rounding_comparisons (k := k) μ hμ hm hcontact
  have hvr := iid_rounding_variance_bound μ hμ hm hm₀ hm₁ hk.le hb hcontact
  change V ≤ (d : ℝ)*((m : ℝ)*(1-(m : ℝ))) -
    (1-f)*(p-(Bin(ℝ,d,m)).real (Iic (k : ℝ)))/binomialSlope n k m at hvr
  have hvr' : V ≤ quotaVariance d x-(1-f)*quotaExcessRatio n k p x := by
    rw [hvariance,quotaExcessRatio,quotaGap,hslope,← hcut, ← mul_div_assoc]
    exact hvr
  have hH : L*V ≤ roundingUpper n k p x := by
    unfold roundingUpper quotaGap
    rw [hvariance,hslope,← hcut]
    change L*V ≤ binomialSlope n k m*((d : ℝ)*((m : ℝ)*(1-(m : ℝ)))) +
      (x-((k : ℝ)+1))*(p-(Bin(ℝ,d,m)).real (Iic (k : ℝ))) at h₂
    nlinarith only [h₂]
  have hr : quotaSlope n k x*V+(x-((k : ℝ)+f))*quotaGap n k p x ≤ L*V := by
    unfold quotaGap
    rw [hslope,← hcut,← hb]
    change (x-b)*(p-(Bin(ℝ,d,m)).real (Iic (k : ℝ))) ≤ (L-binomialSlope n k m)*V at h₁
    nlinarith only [h₁]
  have hstrict : f = 0 → quotaSlope n k x*V+(x-((k : ℝ)+f))*quotaGap n k p x < L*V := by
    intro hf₀
    have hb' : b = (k : ℝ) := by simpa only [hf₀,add_zero] using hb
    have hpR := positive_rounding_disagreement μ hμ (by rw [hm,← hb']; exact hbelow)
      (show k < n+1 by omega) hnon
    have he := h₃ (by simpa only [hb'] using hpR)
    unfold quotaGap
    rw [hslope,← hcut,← hb]
    change (x-b)*(p-(Bin(ℝ,d,m)).real (Iic (k : ℝ))) < (L-binomialSlope n k m)*V at he
    nlinarith only [he]
  have h := chord_inverse_slope_lt hk hu.1.1 hku huv hv.1.2 hux hxd hf.1 hf.2 hchord
    hu.2.symm hv.2.symm hV hL hH hQ hr hvr' hdef hstrict
  rw [(hasDerivAt_binomialChord hk f hp).deriv, neg_neg]
  exact h

end Chord
