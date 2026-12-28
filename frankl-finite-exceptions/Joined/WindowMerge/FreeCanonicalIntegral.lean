module

public import Joined.WindowMerge.CanonicalTransfer
public import Joined.WindowMerge.GrowingLoss
public import Joined.WindowMerge.MeasuredCapOrder

@[expose] public section

open MeasureTheory Set
namespace WindowMerge
set_option maxHeartbeats 1100000 in
theorem free_canonical_integral_step {Ω Γ Ξ Ψ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace Ξ] [MeasurableSpace Ψ]
    (ζ : Measure Ω) (μ : Measure Γ) (ν : Measure Ξ) (ξ : Measure Ψ)
    [IsProbabilityMeasure ζ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    (X Y S : Ω → ℝ) (J : Γ → ℝ) (X₀ : Ξ → ℝ) (Y₀ : Ψ → ℝ)
    (a b c d h ε k K τ n B H : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) (hh : 2 < h) (hh' : h ≤ 13/5) (hε : 0 ≤ ε)
    (hk : 0 ≤ k) (hK : 0 ≤ K) (ht : 0 ≤ τ) (hn : 1 ≤ n) (hB : 0 ≤ B)
    (hk' : k ≤ K/n) (hx : b-a ≤ H) (hy : d-c ≤ H)
    (hscale : ∀ w ∈ Icc 0 H, ε*w ≤ τ/n ∧ 4*w^2*ε+(2*h*w^h*ε)^(2/h)/100 ≤ 1)
    (hX : Measurable X) (hY : Measurable Y) (hS : Measurable S)
    (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hxc : ∀ᵐ x ∂ζ, X x ∈ Icc a b) (hyc : ∀ᵐ x ∂ζ, Y x ∈ Icc c d)
    (hsc : ∀ᵐ x ∂ζ, S x ∈ Icc (a+c) (b+d))
    (hxc₀ : ∀ᵐ x ∂ν, X₀ x ∈ Icc a b) (hyc₀ : ∀ᵐ x ∂ξ, Y₀ x ∈ Icc c d)
    (hxt : ∀ z ∈ Ioc a b, |measuredCutoffTail ζ X z-measuredCutoffTail ν X₀ z| ≤ ε)
    (hyt : ∀ z ∈ Ioc c d, |measuredCutoffTail ζ Y z-measuredCutoffTail ξ Y₀ z| ≤ ε)
    (gain err : ℝ → ℝ) :
    let u := a+c
    let z := b+d
    let δ := ∫ t in u..z, gain t-err t
    let m := ∫ x, S x ∂ζ
    let mx := ∫ x, X x ∂ζ
    let my := ∫ x, Y x ∂ζ
    let x₀ := ∫ x, X₀ x ∂ν
    let y₀ := ∫ x, Y₀ x ∂ξ
    let U := (∫ x, (X₀ x-x₀)^2 ∂ν)+(∫ x, |X₀ x-x₀|^h ∂ν)^(2/h)/100
    let V := (∫ x, (Y₀ x-y₀)^2 ∂ξ)+(∫ x, |Y₀ x-y₀|^h ∂ξ)^(2/h)/100
    let vx := ∫ x, (X x-mx)^2 ∂ζ
    let vy := ∫ x, (Y x-my)^2 ∂ζ
    let ax := ∫ x, |X x-mx|^h ∂ζ
    let ay := ∫ x, |Y x-my|^h ∂ζ
    let W (cap : ℝ) := (∫ x, (min (J x) cap-(m+δ))^2 ∂μ)+
      (∫ x, |min (J x) cap-(m+δ)|^h ∂μ)^(2/h)/100
    IntervalIntegrable gain volume u z → IntervalIntegrable err volume u z →
    (∀ t ∈ Icc u z, 0 ≤ gain t) → (∀ t ∈ Icc u z, 0 ≤ err t) →
    (∀ t ∈ Icc u z, 0 ≤ measuredCutoffTail ζ S t+(gain t-err t)) →
    (∫ t in u..z, (1+|t|)^h*(gain t+err t)) ≤ 1 →
    |m-(mx+my)| ≤ k*τ*(2+4/(h-2))^2*ax^(1/h)*ay^(1/h) →
    (u ≤ m+δ → ∃ cap ∈ Icc u z, (∫ x, min (J x) cap ∂μ) = m+δ ∧
      W cap ≤ (3/2)*(1+B)*(vy+vx+(ay^(2/h)+ax^(2/h))/100)+50000000) →
    |m-x₀-y₀| ≤ (50*K*(2+4/(h-2))^2+1)*τ/n*((U+1)+(V+1)) ∧
    (∃ cap ∈ Icc u z, (∫ x, min (J x) cap ∂μ) = m+δ ∧
      |m+δ-m| ≤ 1 ∧ W cap+1 ≤ (3/2)*(1+B)*((U+1)+(V+1))+50000001*n^(8/5:ℝ)) := by
  intro u z δ m mx my x₀ y₀ U V vx vy ax ay W hg he hg₀ he₀ hdiff hcost hgain hcap
  have huz : u ≤ z := add_le_add hab hcd
  have hlow : u ≤ m+δ := by
    have hs : IntervalIntegrable (measuredCutoffTail ζ S) volume u z := by
      simpa only [one_mul] using measured_weighted_tail_integrable ζ S u z _
        (intervalIntegrable_const (c := (1:ℝ)))
    have h := intervalIntegral.integral_nonneg (μ := volume) huz hdiff
    rw [intervalIntegral.integral_add hs (hg.sub he),measured_tail_mean ζ S hS u z huz hsc] at h
    change m-u+δ ≥ 0 at h
    linarith
  have hU : 0 ≤ U := add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (div_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _) (by norm_num))
  have hV : 0 ≤ V := add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (div_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _) (by norm_num))
  have hvx : 0 ≤ vx := integral_nonneg fun _ => sq_nonneg _
  have hvy : 0 ≤ vy := integral_nonneg fun _ => sq_nonneg _
  have hax : 0 ≤ ax := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hay : 0 ≤ ay := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hpow (t : ℝ) (ht : 0 ≤ t) : (t^(1/h))^2 = t^(2/h) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul ht]
    congr 1; push_cast; ring
  obtain ⟨hmx,hux⟩ := canonical_child_moment_transfer ζ ν X X₀ hX hX₀ a b ε h hab hε
    hh.le hxc hxc₀ hxt
  obtain ⟨hmy,huy⟩ := canonical_child_moment_transfer ζ ξ Y Y₀ hY hY₀ c d ε h hcd hε
    hh.le hyc hyc₀ hyt
  obtain ⟨hex,hpx⟩ := hscale (b-a) ⟨sub_nonneg.mpr hab,hx⟩
  obtain ⟨hey,hpy⟩ := hscale (d-c) ⟨sub_nonneg.mpr hcd,hy⟩
  have hX' : vx+(ax^(1/h))^2/100 ≤ U+1 := by
    rw [hpow ax hax]
    change vx+ax^(2/h)/100 ≤ U+4*(b-a)^2*ε+(2*h*(b-a)^h*ε)^(2/h)/100 at hux
    linarith only [hux,hpx]
  have hY' : vy+(ay^(1/h))^2/100 ≤ V+1 := by
    rw [hpow ay hay]
    change vy+ay^(2/h)/100 ≤ V+4*(d-c)^2*ε+(2*h*(d-c)^h*ε)^(2/h)/100 at huy
    linarith only [huy,hpy]
  have hstep (q : ℝ) := canonical_merge_transfer n τ K k h (1+B) (ax^(1/h)) (ay^(1/h))
    vx vy U V mx my x₀ y₀ m (m+δ) q hn ht hK hk hh (by linarith) hvx hvy hU hV
    hX' hY' (hmx.trans hex) (hmy.trans hey) hk' hgain
  have herr : |m+δ-m| ≤ 1 := by
    rw [add_sub_cancel_left]
    exact (cap_discrepancy_growth u z m (max 1 |m|) h huz (le_max_left _ _) (le_max_right _ _)
      hh.le hh' gain err hg he hg₀ he₀ hcost).1
  constructor
  · exact (hstep 0 (fun _ => ⟨herr,by positivity⟩)).1
  obtain ⟨cap,hc,hmn,hb⟩ := hcap hlow
  refine ⟨cap,hc,hmn,herr,?_⟩
  rw [hpow ax hax] at hX'
  rw [hpow ay hay] at hY'
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hX' hY')
    (by positivity : 0 ≤ (3/2)*(1+B))
  linarith only [hb,hsum,Real.one_le_rpow hn (by norm_num : (0:ℝ) ≤ 8/5)]
end WindowMerge
