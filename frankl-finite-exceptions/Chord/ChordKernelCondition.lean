module

public import Chord.ChordLevel
public import Chord.RoundingVariance
public import Chord.TiltStarHalf

@[expose] public section

/-! State the scalar condition (K*) in per-trial variance units and
apply its unit-deficit case to the first endpoint of the envelope. -/

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ProbabilityTheory

namespace Chord

noncomputable def chordVarianceCap (n k : ℕ) (f m p : ℝ) : ℝ :=
  m*(1-m)-(1-f)*(p-binCDF (n+1) k m)/(((n+1 : ℕ) : ℝ)*binomialSlope n k m)

noncomputable def chordTiltRatio (d : ℕ) (m δ v : ℝ) : ℝ :=
  halfJ d (1-m) (1-δ) v/halfJ d m δ v

def ChordKernelCondition : Prop :=
  ∀ {n k : ℕ} (hd : 7 ≤ n+1) (hk₀ : 0 < k) (hk : k < n) {f p : ℝ},
    f ∈ Ioo 0 1 → p ∈ Ioo 0 1 →
    let d := n+1
    let u := binQuantile (show k < d by omega) p
    let v := binQuantile (show k+1 < d by dsimp [d]; omega) p
    let x := (1-f)*u+f*v
    let m := x/(d : ℝ)
    let δ := x-((k : ℝ)+f)
    let V := chordVarianceCap n k f m p
    f*(1+1/(d : ℝ)) > 2*m → 0 < V →
    ((2/3 < δ ∧ δ < 1 ∧ 1 ≤ v-u ∧ binCDF d 0 (δ/(d : ℝ)) ≤ p ∧
      δ/(d : ℝ)*(1-δ/(d : ℝ)) < V) ∨ δ = 1) →
    chordTiltRatio d m δ V ≤ p/(1-p)

theorem iid_quota_odds_lt_tilt_ratio {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1) {m b L : ℝ} (hm : (∫ y, y ∂μ) = m)
    (hm₀ : 0 < m) (hm₁ : m < 1) (hb : b < (n+1 : ℕ)*m)
    (hp₀ : 0 < iidLowerTail (n+1) μ b) (hp₁ : iidLowerTail (n+1) μ b < 1)
    (hcontact : ∀ᵐ y ∂μ, iidLowerTail n μ (b-y) = iidLowerTail (n+1) μ b-L*(y-m))
    (hnBern : ¬ ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ)) (hδ : (n+1 : ℕ)*m-b ≤ 1) :
    let p := iidLowerTail (n+1) μ b
    p/(1-p) < chordTiltRatio (n+1) m ((n+1 : ℕ)*m-b) (∫ y, (y-m)^2 ∂μ) := by
  intro p
  let d := n+1
  let δ := (d : ℝ)*m-b
  let v := ∫ y, (y-m)^2 ∂μ
  have hd : 0 < (d : ℝ) := by dsimp [d]; positivity
  obtain ⟨hL,hv⟩ := quota_slope_and_variance_pos μ hμ hm hb hp₀ hcontact
  have h := iid_tilt_J_strict μ hμ hm hm₀ hm₁ hb hp₀ hp₁ hcontact hnBern
  have hP : p/L < (d : ℝ)*halfJ d (1-m) (1-δ) v := by
    rw [halfJ,← integral_const_mul]
    simpa only [halfKernel_eq_g_pos,show 1-m+(1-δ)-1 = 1-m-δ by ring,
      mul_div_assoc,mul_assoc] using h.1
  have hN : (d : ℝ)*halfJ d m δ v < (1-p)/L := by
    rw [halfJ,← integral_const_mul]
    simpa only [halfKernel_eq_g_neg,mul_assoc,mul_div_assoc] using h.2 hδ
  have hγ : m+δ-1 < ((d+1 : ℕ) : ℝ)*m := by
    have h := mul_pos hd hm₀
    push_cast
    linarith only [hδ,h]
  have hNp := halfJ_pos hm₀.le hv hγ
  have hPp : 0 < (d : ℝ)*halfJ d (1-m) (1-δ) v :=
    (div_pos hp₀ hL).trans hP
  have ho : (p/L)/((1-p)/L) <
      ((d : ℝ)*halfJ d (1-m) (1-δ) v)/((d : ℝ)*halfJ d m δ v) := by
    apply (div_lt_div_iff₀ (div_pos (sub_pos.mpr hp₁) hL) (mul_pos hd hNp)).mpr
    exact (mul_lt_mul_of_pos_right hP (mul_pos hd hNp)).trans
      (mul_lt_mul_of_pos_left hN hPp)
  rw [div_div_div_cancel_right₀ hL.ne',mul_div_mul_left _ _ hd.ne'] at ho
  exact ho

theorem iid_variance_le_chordVarianceCap {n k : ℕ} (hk : k ≤ n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1)
    {m b f L p : ℝ} (hm : (∫ y, y ∂μ) = m) (hm₀ : 0 < m) (hm₁ : m < 1)
    (hb : b = k+f) (hf : f ≤ 1)
    (hcontact : ∀ᵐ y ∂μ, iidLowerTail n μ (b-y) = iidLowerTail (n+1) μ b-L*(y-m))
    (hmatch : p ≤ iidLowerTail (n+1) μ b) :
    (∫ y, (y-m)^2 ∂μ) ≤ chordVarianceCap n k f m p := by
  let d := n+1
  have hd : 0 < (d : ℝ) := by dsimp [d]; positivity
  let M : I := ⟨m,hm₀.le,hm₁.le⟩
  have hV := iid_rounding_variance_bound (m := M) μ hμ hm hm₀ hm₁ hk hb hcontact
  have hBC := lowerTail_binomial (d := d) (k := k) (by dsimp [d]; omega) M
    (b := (k : ℝ)) le_rfl (lt_add_one _)
  let T := binomialSlope n k m
  change (d : ℝ)*(∫ y, (y-m)^2 ∂μ) ≤ (d : ℝ)*(m*(1-m)) -
    (1-f)*(iidLowerTail d μ b-(Bin(ℝ,d,M)).real (Iic (k : ℝ)))/T at hV
  rw [hBC] at hV
  have hT : 0 < T := mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk)) (pow_pos hm₀ _))
    (pow_pos (sub_pos.mpr hm₁) _)
  have h' := hV.trans (sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hmatch (binCDF d k m)) (sub_nonneg.mpr hf))
    hT.le) _)
  apply (mul_le_mul_iff_of_pos_left hd).mp
  change _ ≤ (d : ℝ)*(m*(1-m)-(1-f)*(p-binCDF d k m)/((d : ℝ)*T))
  rw [mul_sub]
  rw [show (d : ℝ)*((1-f)*(p-binCDF d k m)/((d : ℝ)*T)) =
    (1-f)*(p-binCDF d k m)/T by field_simp [hd.ne',hT.ne']]
  exact h'

end Chord
