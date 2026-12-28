module

public import Chord.FirstLevelContact
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! The two barriers used when continuing along the upper quantile's
mean segment, parameterized by the decrease in mean. -/

open Set

namespace Chord

private theorem le_function_of_nonneg_derivative_below {F slope : ℝ → ℝ} {b c : ℝ}
    (hc : 0 < c) (hstart : c ≤ F 0)
    (hD : ∀ x ∈ Icc 0 b, HasDerivAt F (slope x) x)
    (hs : ∀ x ∈ Icc 0 b, F x ∈ Icc 0 c → 0 ≤ slope x) :
    ∀ x ∈ Icc 0 b, c ≤ F x := by
  intro x hx
  by_contra! hbad
  have hb : 0 ≤ b := hx.1.trans hx.2
  have hden : 0 < 2*(1+b) := by positivity
  let ε := min c (c-F x)/(2*(1+b))
  have hε : 0 < ε := div_pos (lt_min hc (sub_pos.mpr hbad)) hden
  have hεc : ε*(2*(1+b)) ≤ c := (le_div_iff₀ hden).mp
    (div_le_div_of_nonneg_right (min_le_left _ _) hden.le)
  have hεx : ε*(2*(1+b)) ≤ c-F x := (le_div_iff₀ hden).mp
    (div_le_div_of_nonneg_right (min_le_right _ _) hden.le)
  let G (t : ℝ) := c-ε*(1+t)-F t
  have hG (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivAt G (-ε-slope t) t := by
    have h := ((hasDerivAt_id t).const_add 1).const_mul ε
    have h' : HasDerivAt (fun t : ℝ => c-ε*(1+t)) (-ε) t := by
      simpa only [id_eq,mul_one] using h.const_sub c
    exact h'.sub (hD t ht)
  have hGc : ContinuousOn G (Icc 0 b) :=
    fun t ht => (hG t ht).continuousAt.continuousWithinAt
  have hG₀ : G 0 ≤ 0 := by dsimp [G]; linarith only [hε,hstart]
  have hGcap : ∀ t ∈ Icc 0 b, G t ≤ 0 := by
    apply le_level_on_Icc_of_deriv_neg_at_level hGc hG₀
    intro t ht hEq
    have hFt : F t = c-ε*(1+t) := by dsimp [G] at hEq; linarith only [hEq]
    have htε := mul_le_mul_of_nonneg_left ht.2 hε.le
    have htε₀ := mul_nonneg hε.le (show 0 ≤ 1+t by linarith only [ht.1])
    have hFt' : F t ∈ Icc 0 c :=
      ⟨by nlinarith only [hFt,hεc,htε,hc],by linarith only [hFt,htε₀]⟩
    exact ⟨_,by linarith only [hε,hs t ht hFt'],hG t ht⟩
  have he := hGcap x hx
  dsimp [G] at he
  have hxe := mul_le_mul_of_nonneg_left hx.2 hε.le
  nlinarith only [he,hεx,hxe,hε,mul_nonneg hε.le hb]

theorem chord_mean_upper_segment {F slope : ℝ → ℝ} {b δ₀ lower : ℝ}
    (hD : ∀ x ∈ Icc 0 b, HasDerivAt F (slope x) x)
    (hstart : F 0 = δ₀) (hlower : 0 < lower) (hlo : lower ≤ δ₀)
    (hpos : ∀ x ∈ Icc 0 b, F x ∈ Icc 0 lower → 0 ≤ slope x)
    (hbound : ∀ x ∈ Icc 0 b, lower ≤ F x → F x = δ₀+(445/1000)*x → slope x < 445/1000) :
    ∀ x ∈ Icc 0 b, lower ≤ F x ∧ F x ≤ δ₀+(445/1000)*x := by
  have hlow := le_function_of_nonneg_derivative_below hlower (hstart.symm ▸ hlo) hD hpos
  let G (x : ℝ) := F x-(445/1000)*x
  have hG (x : ℝ) (hx : x ∈ Icc 0 b) : HasDerivAt G (slope x-445/1000) x := by
    have h : HasDerivAt (fun y : ℝ => (445/1000)*y) (445/1000) x := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id x).const_mul (445/1000)
    exact (hD x hx).sub h
  have hGc : ContinuousOn G (Icc 0 b) := fun x hx => (hG x hx).continuousAt.continuousWithinAt
  have hG₀ : G 0 ≤ δ₀ := by simp [G,hstart]
  have hBarrier : ∀ x ∈ Icc 0 b, G x ≤ δ₀ := by
    apply le_level_on_Icc_of_deriv_neg_at_level hGc hG₀
    intro x hx he
    have hx' : F x = δ₀+(445/1000)*x := by dsimp [G] at he; linarith only [he]
    exact ⟨_,sub_neg.mpr (hbound x hx (hlow x hx) hx'),hG x hx⟩
  intro x hx
  refine ⟨hlow x hx,?_⟩
  have h := hBarrier x hx
  dsimp [G] at h
  linarith only [h]

end Chord
