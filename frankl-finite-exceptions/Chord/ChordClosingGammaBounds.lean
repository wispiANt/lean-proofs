module

public import Chord.ChordClosingInterpolation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Chord

theorem chord_gamma_zero_branch {a b c h f : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 1) (hf₀ : 0 ≤ f) (hf₁ : f < 1)
    (hb : b = c*h) (ha : a ≤ 1) (hgeom : b ≤ 1-a-b)
    (hlarge : a+2*f*b < f*(1+h)) (he : f*(1-b)-a ≤ 0) :
    1-b-(1-c)/c ≤ (1-a-b)/(1-f) := by
  let e := f*(1-b)-a
  let D := 1-a-b
  have hf : 0 < 1-f := sub_pos.mpr hf₁
  have hfe : f*D ≤ a*(1-f) := by
    dsimp [D]
    nlinarith only [he]
  have hfb : f*b ≤ 1-f := ((mul_le_mul_of_nonneg_left hgeom hf₀).trans hfe).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ha hf.le)
  have hratio : f*h/(1-f) ≤ 1/c := by
    apply (div_le_div_iff₀ hf hc).mpr
    rw [mul_assoc, mul_comm h c, ← hb,one_mul]
    exact hfb
  have hE : -f*h*(1-c) < e := by
    dsimp [e]
    rw [hb] at hlarge ⊢
    nlinarith only [hlarge]
  have hR : -(1-c)/c ≤ e/(1-f) := by
    have hh := mul_le_mul_of_nonneg_left hratio (sub_nonneg.mpr hc₁)
    have he' := div_le_div_of_nonneg_right hE.le hf.le
    rw [show -f*h*(1-c)/(1-f) = -((1-c)*(f*h/(1-f))) by ring] at he'
    exact (by
      have hu := neg_le_neg hh
      simpa only [← mul_div_assoc, mul_one, neg_div] using hu :
      -(1-c)/c ≤ -((1-c)*(f*h/(1-f)))).trans he'
  have hF : D/(1-f) = 1-b+e/(1-f) := by
    dsimp [D,e]
    field_simp [hf.ne']
    ring
  rw [show (1-a-b)/(1-f)=D/(1-f) by rfl,hF]
  rw [neg_div] at hR
  linarith only [hR]

theorem chord_gamma_lower_of_quotient {f z r D T N : ℝ}
    (hf₀ : 0 ≤ f) (hf₁ : f ≤ 1) (hz : 0 ≤ z) (hzr : z ≤ r) (hD : 0 ≤ D)
    (hN : 0 ≤ N) (hT : N ≤ T-r*D) :
    N/(1+r) ≤ (T-z*D)/(1+f*z) := by
  have hr := hz.trans hzr
  have hd : 0 < 1+f*z := by positivity
  have hdr : 0 < 1+r := by positivity
  have hz' : f*z ≤ r := (mul_le_of_le_one_left hz hf₁).trans hzr
  have h₁ : N/(1+r) ≤ N/(1+f*z) :=
    div_le_div_of_nonneg_left hN hd (by linarith only [hz'])
  have h₂ : N ≤ T-z*D := hT.trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hzr hD) T)
  exact h₁.trans (div_le_div_of_nonneg_right h₂ hd.le)

theorem chord_gamma_alpha_one_numerator {a b c f V d₀ s : ℝ}
    (hc : 0 ≤ c) (hf₀ : 0 ≤ f) (hf₁ : f ≤ 1)
    (hV : 0 < V) (hd₀ : s ≤ d₀) (hQ : (d₀-s)/2 ≤ 1-b) :
    let q := (d₀-s)*c/(2*V)
    let e := f*(1-b)-a-(1-f)*f*q
    let D := 1-a-b
    (1-b)/D+q-c*D/V ≤ (1-b)/D+f*q-c*e/V := by
  intro q e D
  have hq : 0 ≤ q := div_nonneg (mul_nonneg (sub_nonneg.mpr hd₀) hc) (by positivity)
  have h₁ : q ≤ (c/V)*(1-b) := by
    have hh := mul_le_mul_of_nonneg_left hQ (div_nonneg hc hV.le)
    convert hh using 1
    dsimp [q]
    ring
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hf₁)
  have h₃ : 0 ≤ (c/V)*(1-f)*f*q :=
    mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hc hV.le)
      (sub_nonneg.mpr hf₁)) hf₀) hq
  dsimp [D,e]
  simp only [div_eq_mul_inv] at h₂ h₃ ⊢
  nlinarith only [h₂,h₃]

end Chord
