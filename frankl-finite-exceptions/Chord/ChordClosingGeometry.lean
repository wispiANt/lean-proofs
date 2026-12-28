module

public import Chord.ChordSpacingRanges
public import Chord.ChordKernelStart

@[expose] public section

/-! Quantile geometry in the total-variance units used by the finite
closing inequality. The variance cap admits either the full quadratic
slope term or any smaller nonnegative term. -/

open Set

namespace Chord.AnalyticKernel

theorem chord_closing_geometry {n k : ℕ} (hd : 7 ≤ n+1) (hk₀ : 0 < k)
    (hk : k < n) {f p : ℝ} (hf : f ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) :
    let d := n+1
    let u := binQuantile (show k < d by omega) p
    let v := binQuantile (show k+1 < d by dsimp [d]; omega) p
    let c := v-u
    let x := (1-f)*u+f*v
    let m := x/(d : ℝ)
    let δ := x-((k : ℝ)+f)
    let h := 1/(d : ℝ)
    let D := 1-2*u*h-c*h
    let Vi := u*(1-u*h)
    let Vj := Vi+c*D
    let qmax := quotaSlopeDecay n k u*(f*c)/2
    let V := (d : ℝ)*chordVarianceCap n k f m p
    f*(1+h) > 2*m →
    ((2/3 < δ ∧ δ ≤ 1 ∧ 1 ≤ c) ∨ δ = 1) →
    c ∈ Icc (91/100) (11/10) ∧
    m ∈ Ioo 0 (1/2) ∧ 0 < D ∧ 0 < Vi ∧
    Vj = v*(1-v*h) ∧
    (1-f)*c*h ≤ (33/50)*m ∧ (1-f)*c*h ≤ 73/1000 ∧
    0 ≤ qmax ∧ ∀ q ∈ Icc 0 qmax,
      let Vhat := Vi+f*c*(f*(1-c*h)-2*u*h-(1-f)*q)
      V ≤ Vhat ∧ Vhat ≤ Vj := by
  intro d u v c x m δ h D Vi Vj qmax V hfmu hAlt
  have hk' : k < d := by dsimp [d]; omega
  have hk'' : k+1 < d := by dsimp [d]; omega
  have hu := binQuantile_spec hk' hp
  have hv := binQuantile_spec hk'' hp
  have hd' : 0 < (d : ℝ) := lt_trans hu.1.1 hu.1.2
  have h₁ : f*(1+(d : ℝ)⁻¹) > 2*x*(d : ℝ)⁻¹ := by
    simpa only [m,h,one_div,div_eq_mul_inv,one_mul,mul_assoc] using hfmu
  obtain ⟨hc,hvhalf,he₁,he₂⟩ := chord_spacing_ranges hd hk₀ hk hf hp h₁ hAlt
  have hC : 0 < c := (by norm_num : (0 : ℝ) < 91/100).trans_le hc.1
  have huv : u < v := sub_pos.mp hC
  have hx : x = u+f*c := by unfold x c; ring
  have hux : u < x := by rw [hx]; exact lt_add_of_pos_right _ (mul_pos hf.1 hC)
  have hxv : x < v := by
    rw [hx]
    have hd := mul_lt_of_lt_one_left hC hf.2
    dsimp [c] at hd
    linarith only [hd]
  have hm : m ∈ Ioo 0 (1/2) := by
    constructor
    · exact div_pos (hu.1.1.trans hux) hd'
    · exact (div_lt_iff₀ hd').mpr (by linarith only [hxv,hvhalf])
  have hD : 0 < D := by
    have huvd : (2*u+c)/(d : ℝ) < 1 := (div_lt_one hd').mpr (by
      dsimp only [c]
      linarith only [huv,hvhalf])
    unfold D h
    rw [add_div] at huvd
    simpa only [mul_one_div] using (show 0 < 1-(2*u)/(d : ℝ)-c/(d : ℝ) by linarith only [huvd])
  have hVi : 0 < Vi := by
    unfold Vi h
    rw [mul_one_div]
    exact mul_pos hu.1.1 (sub_pos.mpr (by linarith only [(div_lt_one hd').mpr hu.1.2]))
  have hVj : Vj = v*(1-v*h) := by unfold Vj Vi D c; ring
  have hmode : (k : ℝ)*(n+1 : ℕ) ≤ (n : ℝ)*u := by
    have hδ₀ : 2/3 < δ := hAlt.elim And.left (fun he => he ▸ by norm_num)
    have hδ₁ : δ ≤ 1 := hAlt.elim (fun ha => ha.2.1) le_of_eq
    have huk : (1/2 : ℝ) ≤ u-k := by
      by_cases hshort : 1 ≤ c
      · have hr := chord_deficit_range_of_slope_ge_one hk (Ioo_subset_Ico_self hf) hp hshort hδ₀ hδ₁
        linarith only [hr.1]
      · have hδ : δ = 1 := hAlt.elim (fun ha => (hshort ha.2.2).elim) id
        unfold δ at hδ
        rw [hx] at hδ
        have hs := mul_nonneg hf.1.le (sub_nonneg.mpr (le_of_not_ge hshort))
        linarith only [hδ,hs]
    have h := mul_le_mul_of_nonneg_right huk hd'.le
    dsimp only [d] at h hvhalf
    push_cast at h hvhalf ⊢
    nlinarith only [h,hvhalf,huv]
  have hqmax : 0 ≤ qmax := by
    unfold qmax
    exact div_nonneg (mul_nonneg (quotaSlopeDecay_nonneg hk.le hu.1 hmode)
      (mul_nonneg hf.1.le hC.le)) (by norm_num)
  refine ⟨hc,hm,hD,hVi,hVj,?_,?_,hqmax,?_⟩
  · simpa only [m,h,one_div,div_eq_mul_inv,one_mul,mul_assoc] using he₁
  · simpa only [h,one_div] using he₂
  intro q hq Vhat
  let E := f*(1-c*h)-2*u*h-(1-f)*q
  have hcap := chordVarianceCap_le_quadratic_interpolant hk.le
    hu.1.1 huv hv.1.2 hvhalf ⟨hf.1.le,hf.2.le⟩ hmode hu.2
  have hV₀ : V ≤ Vi+f*c*(f*(1-c*h)-2*u*h-(1-f)*qmax) := by
    unfold V m Vi qmax h
    rw [hx]
    simpa only [mul_one_div] using hcap.1
  have hE : f*(1-c*h)-2*u*h-(1-f)*qmax ≤ E := by
    dsimp [E]
    linarith only [mul_le_mul_of_nonneg_left hq.2 (sub_nonneg.mpr hf.2.le)]
  have hq₀ : 0 ≤ (1-f)*q := mul_nonneg (sub_nonneg.mpr hf.2.le) hq.1
  have hb : 0 ≤ 1-c*h := by
    unfold h
    rw [mul_one_div]
    apply sub_nonneg.mpr ((div_le_one hd').mpr _)
    dsimp [c]
    linarith only [hu.1.1,hv.1.2]
  have hED : E ≤ D := by
    dsimp [E,D]
    nlinarith only [hq₀,mul_nonneg (sub_nonneg.mpr hf.2.le) hb]
  constructor
  · exact hV₀.trans (add_le_add_right (mul_le_mul_of_nonneg_left hE (mul_nonneg hf.1.le hC.le)) Vi)
  · exact (add_le_add_right (mul_le_mul_of_nonneg_left hED (mul_nonneg hf.1.le hC.le)) Vi).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hC.le hf.2.le) hD.le) Vi)

end Chord.AnalyticKernel
