module

public import Chord.ChordRatioEndpoints
public import Chord.ChordRankGeometry
public import Chord.RatioDensityOrigin
public import Chord.ChordVarianceReduction

@[expose] public section

open Set

namespace Chord

theorem chordTiltRatio_antitone_deficit {d : ℕ} (hd : 0 < d)
    {m δ₀ δ v : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1)
    (hδ₀ : 0 < δ₀) (hle : δ₀ ≤ δ) (hδ₁ : δ ≤ 1) (hv : 0 < v) :
    chordTiltRatio d m δ v ≤ chordTiltRatio d m δ₀ v := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  exact (J_ratio_strict_antitone_deficit hm₀ hm₁ hv hlt
    (by push_cast; nlinarith only [hδ₀,mul_pos hd₀ (sub_pos.mpr hm₁)])
    (by push_cast; nlinarith only [hδ₁,mul_pos hd₀ hm₀])).le

theorem chordTiltRatio_le_at_lower_quantile {n k : ℕ} (hk : k < n) {u m δ p : ℝ}
    (hu : 0 < u) (hd : u < ((n+1 : ℕ) : ℝ)) (hum : u/((n+1 : ℕ) : ℝ) ≤ m) (hm : m < 1)
    (hδ₀ : 0 < u-k) (hδ : u-k ≤ δ) (hδ₁ : δ ≤ 1)
    (hp : binCDF (n+1) k (u/((n+1 : ℕ) : ℝ)) = p) :
    chordTiltRatio (n+1) m δ ((u/((n+1 : ℕ) : ℝ))*(1-u/((n+1 : ℕ) : ℝ))) ≤ p/(1-p) := by
  let d := n+1
  let a := u/(d : ℝ)
  let V := a*(1-a)
  have hd₀ : 0 < (d : ℝ) := by dsimp [d]; positivity
  have ha₀ : 0 < a := div_pos hu hd₀
  have ha₁ : a < 1 := (div_lt_one hd₀).mpr hd
  have hv := mul_pos ha₀ (sub_pos.mpr ha₁)
  have he : (d : ℝ)*a-k = u-k := by dsimp only [a]; rw [mul_div_cancel₀ _ hd₀.ne']
  have hB := chordTiltRatio_eq_binomialOdds hk.le ha₀ ha₁
  rw [he,hp] at hB
  calc
    chordTiltRatio d m δ V ≤ chordTiltRatio d a δ V :=
      chordTiltRatio_antitone_mean (Nat.succ_pos n) ha₀ hum hm ⟨hδ₀.trans_le hδ,hδ₁⟩ hv
    _ ≤ chordTiltRatio d a (u-k) V :=
      chordTiltRatio_antitone_deficit (Nat.succ_pos n) ha₀ ha₁ hδ₀ hδ hδ₁ hv
    _ = _ := hB

theorem chordTiltRatio_le_below_lower_quantile {n k : ℕ} (hk : k < n) {u m δ p V : ℝ}
    (hu : 0 < u) (hd : u < ((n+1 : ℕ) : ℝ)) (hum : u/((n+1 : ℕ) : ℝ) ≤ m) (hm : m < 1)
    (hδ₀ : 0 < u-k) (hδ : u-k ≤ δ) (hδ₁ : δ ≤ 1) (hδ₂ : 2/3 < δ)
    (hp : binCDF (n+1) k (u/((n+1 : ℕ) : ℝ)) = p) (hp₁ : p < 1) (hv : 0 < V)
    (hV : V ≤ (u/((n+1 : ℕ) : ℝ))*(1-u/((n+1 : ℕ) : ℝ)))
    (hleft : δ = 1 ∨
      δ/((n+1 : ℕ) : ℝ)*(1-δ/((n+1 : ℕ) : ℝ)) ≤ V ∧
      δ/((n+1 : ℕ) : ℝ) ≤ m ∧ binCDF (n+1) 0 (δ/((n+1 : ℕ) : ℝ)) ≤ p) :
    chordTiltRatio (n+1) m δ V ≤ p/(1-p) := by
  let d := n+1
  let a := δ/(d : ℝ)
  let v := a*(1-a)
  let U := (u/(d : ℝ))*(1-u/(d : ℝ))
  have hd₀ : 0 < (d : ℝ) := by dsimp [d]; positivity
  have hm₀ : 0 < m := (div_pos hu hd₀).trans_le hum
  have hd' : 1 < (d : ℝ) := by dsimp [d]; push_cast; exact lt_add_of_pos_left _ (Nat.cast_pos.mpr (by omega))
  have ha₀ : 0 < a := div_pos (by linarith only [hδ₂]) hd₀
  have ha₁ : a < 1 := (div_lt_one hd₀).mpr (hδ₁.trans_lt hd')
  have hU : chordTiltRatio d m δ U ≤ p/(1-p) :=
    chordTiltRatio_le_at_lower_quantile hk hu hd hum hm hδ₀ hδ hδ₁ hp
  have hδ' : δ ∈ Ioc (0 : ℝ) 1 := ⟨by linarith only [hδ₂],hδ₁⟩
  rcases hleft with he | ⟨hV',ha,hB⟩
  · have hP : 1-m+(1-δ)-1 < ((d+1 : ℕ) : ℝ)*(1-m) := by
      push_cast
      nlinarith only [hδ'.1,mul_pos hd₀ (sub_pos.mpr hm)]
    have hN : m+δ-1 < ((d+1 : ℕ) : ℝ)*m := by
      push_cast
      nlinarith only [hδ'.2,mul_pos hd₀ hm₀]
    have hmono := J_ratio_mono_of_density_ratio_antitone hm₀ hm hP hN
      (kernelDensity_ratio_antitone_of_large_deficit hm₀ hm (by linarith only [he,hm₀]))
    exact (hmono hv (hv.trans_le hV) hV).trans hU
  · have hv₀ := mul_pos ha₀ (sub_pos.mpr ha₁)
    have hstar := chordTiltRatio_antitone_mean (Nat.succ_pos n) ha₀ ha hm hδ' hv₀
    have hC := chordTiltRatio_eq_binomialOdds (n := n) (Nat.zero_le n) ha₀ ha₁
    have he : (d : ℝ)*a-(0 : ℕ) = δ := by
      dsimp only [a]
      rw [Nat.cast_zero,sub_zero,mul_div_cancel₀ _ hd₀.ne']
    rw [he] at hC
    have hB₀ : 0 ≤ binCDF d 0 a := by
      simpa [binCDF] using (pow_nonneg (sub_nonneg.mpr ha₁.le) d)
    have hC' := (hstar.trans_eq hC).trans (chordOdds_mono hB₀ hB hp₁)
    exact chordTiltRatio_le_of_variance_between (Nat.succ_pos n) hm₀ hm hδ'
      (by linarith only [hm₀,hδ₂]) hv₀ hV' hV hC' hU

theorem chordVarianceCap_le_quadratic_interpolant {n k : ℕ} (hk : k ≤ n)
    {u v f p : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < ((n+1 : ℕ) : ℝ))
    (hvhalf : 2*v ≤ ((n+1 : ℕ) : ℝ)) (hf : f ∈ Icc 0 1) (hmode : (k : ℝ)*(n+1 : ℕ) ≤ (n : ℝ)*u)
    (hp : binCDF (n+1) k (u/((n+1 : ℕ) : ℝ)) = p) :
    let d : ℝ := ((n+1 : ℕ) : ℝ)
    let c := v-u
    let x := u+f*c
    let q := quotaSlopeDecay n k u*(f*c)/2
    let e := f*(1-c/d)-2*u/d-(1-f)*q
    let U := u*(1-u/d)+f*c*e
    d*chordVarianceCap n k f (x/d) p ≤ U ∧ U ≤ v*(1-v/d) := by
  intro d c x q e U
  have hd : 0 < d := hu.trans (huv.trans hv)
  have hc : 0 < c := sub_pos.mpr huv
  have hfc : 0 ≤ f*c := mul_nonneg hf.1 hc.le
  have hux : u ≤ x := le_add_of_nonneg_right hfc
  have hxv : x ≤ v := by
    have h := mul_le_of_le_one_left hc.le hf.2
    dsimp only [x,c] at *
    linarith only [h]
  have hx := hxv.trans_lt hv
  have hq : 0 ≤ q := div_nonneg (mul_nonneg
    (quotaSlopeDecay_nonneg hk ⟨hu,huv.trans hv⟩ hmode) hfc) (by norm_num)
  have he : U = x*(1-x/d)-(1-f)*(f*c*(1+q)) := by
    dsimp only [U,e,x]
    ring
  refine ⟨?_,?_⟩
  · have hA := quotaExcessRatio_ge_quadratic_after_mode hk hu hx hux hmode
    rw [hp] at hA
    have hA' : f*c*(1+q) ≤ quotaExcessRatio n k p x := by
      convert hA using 1
      dsimp only [q,x]
      ring
    rw [he]
    calc
      _ = x*(1-x/d)-(1-f)*quotaExcessRatio n k p x := by
        dsimp only [chordVarianceCap,quotaExcessRatio,quotaGap,quotaSlope]
        generalize (p-binCDF (n+1) k (x/d)) = r
        have hL : binomialSlope n k (x/d) ≠ 0 :=
          (quotaSlope_pos hk (hu.trans_le hux) hx).ne'
        change d*(x/d*(1-x/d)-(1-f)*r/(d*binomialSlope n k (x/d))) =
          x*(1-x/d)-(1-f)*(r/binomialSlope n k (x/d))
        field_simp [hd.ne',hL]
      _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left hA' (sub_nonneg.mpr hf.2)) _
  · have hdC : 0 ≤ 1-c/d := by
      apply sub_nonneg.mpr ((div_le_one hd).mpr _)
      dsimp only [c]
      linarith only [hu,hv]
    have he' : e ≤ 1-2*u/d-c/d := by
      have h := mul_nonneg (sub_nonneg.mpr hf.2) (add_nonneg hdC hq)
      dsimp only [e]
      nlinarith only [h]
    have hvU : u*(1-u/d)+c*(1-2*u/d-c/d) = v*(1-v/d) := by
      dsimp only [c]
      ring
    have hsign : 0 ≤ 1-2*u/d-c/d := by
      have hh : (2*u+c)/d ≤ 1 := (div_le_one hd).mpr (by
        dsimp only [c,d]
        linarith only [huv,hvhalf])
      rw [add_div] at hh
      linarith only [hh]
    rw [← hvU]
    have ht := (mul_le_mul_of_nonneg_left he' hfc).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hc.le hf.2) hsign)
    exact add_le_add (le_refl _) ht

end Chord
