module

public import Chord.ChordClosingDeficitGeometry
public import Chord.ChordClosingQuantileLevels
public import Chord.ChordFiniteKernelRanges
public import Chord.ChordFiniteUpperMeanRange
public import Chord.ChordFiniteMeanSecants

@[expose] public section

/-! The two mean estimates imply the endpoint level bounds and
the mean secants used in the five scalar closing applications. -/

open Set

namespace Chord.AnalyticKernel

def ChordClosingMeanEstimates (d : ℕ) (L : ℝ) : Prop :=
  let h := (d : ℝ)⁻¹
  let G (m V : ℝ) := chordLevelDeficit d m (V/(d : ℝ)) L
  let S (m V : ℝ) := -levelDifferential d L m V (1,0)
  (∀ {m V : ℝ}, m ∈ Ioc 0 (1/2) →
    G m V ∈ Icc (2/3-(2/5)*m) (109/100) →
    (1+G m V)*(1-m) ≤ V → h*V ≤ m*(1-m) → h ≤ chordRangeMeanStep m →
      458/1000-(23/100)*G m V-(8/100)*m ≤ S m V) ∧
  (∀ {m V : ℝ}, m ∈ Ioc 0 (1/2) →
    G m V ∈ Icc ((2-m)/3) (28/25) →
    (196/100+G m V)*(1-m-chordRangeWidth m) ≤ V →
    h*V ≤ chordRangeVarianceCap m → h ≤ chordRangeMeanStep m →
      S m V ≤ 39/100-(2/100)*G m V+(11/100)*m)

theorem chord_closing_mean_secants {n k : ℕ} (hd : 7 ≤ n+1) (hk₀ : 0 < k)
    (hk : k < n) {f p : ℝ} (hf : f ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) :
    let d := n+1
    let u := binQuantile (show k < d by omega) p
    let v := binQuantile (show k+1 < d by dsimp [d]; omega) p
    let c := v-u
    let x := (1-f)*u+f*v
    let δ₀ := u-k
    let δ₁ := v-(k+1 : ℕ)
    let δ := x-((k : ℝ)+f)
    let h := (d : ℝ)⁻¹
    let m := x*h
    let Vi := u*(1-u*h)
    let Vj := v*(1-v*h)
    let L := p/(1-p)
    let G (V : ℝ) := chordLevelDeficit d m (V/(d : ℝ)) L
    f*(1+h) > 2*m →
    ((2/3 < δ ∧ δ ≤ 1 ∧ 1 ≤ c) ∨ δ = 1) →
    ChordClosingMeanEstimates d L →
    G Vi ≤ δ₀ ∧ G Vj ≤ 138/125 ∧
    ∃ m₁ m₂ : ℝ,
      458/1000-(23/100)*δ₀-(8/100)*(v*h) ≤ m₁ ∧ m₁ < 1 ∧
      m₂ ≤ 39/100-(2/100)*min δ₁ 1+(11/100)*(v*h) ∧
      G Vi = δ₀-m₁*f*c*h ∧ G Vj = δ₁+m₂*(1-f)*c*h := by
  intro d u v c x δ₀ δ₁ δ h m Vi Vj L G hfmu hAlt hEst
  have hfmu' : f*(1+h) > 2*x*h := by simpa only [m,mul_assoc] using hfmu
  obtain ⟨hc,hvhalf,hw,hsmall⟩ := chord_spacing_ranges hd hk₀ hk hf hp hfmu' hAlt
  change c ∈ Icc (91/100) (11/10) at hc
  change 2*v ≤ (d : ℝ) at hvhalf
  change (1-f)*c*h ≤ (33/50)*x*h at hw
  change (1-f)*c*h ≤ 73/1000 at hsmall
  obtain ⟨hu,hufloor,hvfloor,hδ₀r,hδ₁r,hδs,hcap,_,_⟩ :=
    chord_closing_deficit_geometry hd hk₀ hk hf hp hfmu hAlt
  change 5/3 ≤ u at hu
  change 1+δ₀ ≤ u at hufloor
  change 2+δ₁ ≤ v at hvfloor
  change δ₀ ∈ Ioc (2/3) (109/100) at hδ₀r
  change 2/3 < δ₁ at hδ₁r
  change c < 1 → 1 ≤ δ₀ at hδs
  change δ₁+(445/1000)*(v*h-m) ≤ 138/125 at hcap
  have hd₀ : 0 < d := Nat.succ_pos n
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd₀
  have hH : h ≤ 1/7 := by
    simpa only [h,one_div] using
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 7) (show (7 : ℝ) ≤ d by exact_mod_cast hd)
  have hh : 0 < h := inv_pos.mpr hd'
  have hc' : 0 < c := (by norm_num : (0 : ℝ) < 91/100).trans_le hc.1
  have hx : x = u+f*c := by unfold x c; ring
  have hU : 0 < u*h := mul_pos (by linarith only [hu]) hh
  have hum : u*h < m := by
    have he : m-u*h = f*c*h := by unfold m; rw [hx]; ring
    linarith only [he,mul_pos (mul_pos hf.1 hc') hh]
  have hwidth : v*h-m = (1-f)*c*h := by unfold m; rw [hx]; unfold c; ring
  have hmv : m < v*h := by
    linarith only [hwidth,mul_pos (mul_pos (sub_pos.mpr hf.2) hc') hh]
  have hy : v*h ≤ 1/2 := by
    have ht := mul_le_mul_of_nonneg_right hvhalf hh.le
    rw [mul_assoc,show (d : ℝ)*h = 1 from mul_inv_cancel₀ hd'.ne'] at ht
    linarith only [ht]
  have hVi : 0 < Vi := by unfold Vi; exact mul_pos (by linarith only [hu]) (by linarith only [hum,hmv,hy])
  have hVj : 0 < Vj := by unfold Vj; exact mul_pos (by linarith only [hvfloor,hδ₁r]) (by linarith only [hy])
  have hL : 0 < L := div_pos hp.1 (sub_pos.mpr hp.2)
  obtain ⟨hi,hj⟩ := chordLevelDeficit_at_adjacent_quantiles hk hp
  have hi' : chordLevelDeficit d (u*h) (Vi/(d : ℝ)) L = δ₀ := by
    simpa only [Vi,h,div_eq_mul_inv,δ₀,L] using hi
  have hj' : chordLevelDeficit d (v*h) (Vj/(d : ℝ)) L = δ₁ := by
    simpa only [Vj,h,div_eq_mul_inv,δ₁,L] using hj
  have hmx : m = (u+f*c)*h := by unfold m; rw [hx]
  have hlo := finiteChordLevel_lowerMean_range hd₀ hL hu hδs hufloor hc ⟨hf.1.le,hf.2.le⟩ hδ₀r
  dsimp only at hlo
  rw [← hmx] at hlo
  have hLow := hlo hH (hmv.le.trans hy) hi' (fun t ht hG hfloor hν hs =>
    hEst.1 ⟨hU.trans_le ht.1,ht.2.trans (hmv.le.trans hy)⟩ hG hfloor hν hs)
  have hHi := finiteChordLevel_upperMean_range hd₀ hL hu hvfloor hδ₁r hH hum.le hmv.le hy
    (by change v*h-m ≤ (33/50)*m; rw [hwidth]; simpa only [m,mul_assoc] using hw) (hwidth.trans_le hsmall) hcap hj'
    (fun t ht hG hfloor hν hs => hEst.2 ⟨(hU.trans hum).trans_le ht.1,ht.2.trans hy⟩ hG hfloor hν hs)
  have hlowScope := hLow m ⟨hum.le,le_rfl⟩
  have hhiScope := hHi m ⟨le_rfl,hmv.le⟩
  refine ⟨hlowScope.2.1,hhiScope.2.1.trans hcap,?_⟩
  have hLowSlope (t : ℝ) (ht : t ∈ Icc (u*h) m) :
      458/1000-(23/100)*δ₀-(8/100)*(v*h) ≤ -levelDifferential d L t Vi (1,0) ∧
      -levelDifferential d L t Vi (1,0) < 1 := by
    have hR := hLow t ht
    have hgeo := chordRange_lower_mean_geometry hu hc ⟨hf.1.le,hf.2.le⟩ hh hH hδ₀r.1 hδs hufloor
      (by simpa only [← hmx] using ht) (ht.2.trans (hmv.le.trans hy))
    have hSlope := hEst.1 ⟨hU.trans_le ht.1,ht.2.trans (hmv.le.trans hy)⟩
      ⟨hR.1.le,hR.2.1.trans hδ₀r.2⟩
      ((mul_le_mul_of_nonneg_right (add_le_add_right hR.2.1 1)
        (by linarith only [ht.2,hmv,hy])).trans hgeo.1) hgeo.2.1 hgeo.2.2.1
    exact ⟨by linarith only [hSlope,hR.2.1,ht.2,hmv],hR.2.2.2⟩
  have hHiSlope (t : ℝ) (ht : t ∈ Icc m (v*h)) :
      -levelDifferential d L t Vj (1,0) ≤ 39/100-(2/100)*min δ₁ 1+(11/100)*(v*h) := by
    have hS := (hHi t ht).2.2
    linarith only [hS,ht.2]
  obtain ⟨m₁,m₂,hm₁,hm₁',hm₂,hl,hr⟩ :=
    finiteChordLevel_mean_secants hd₀ hU hum hmv (hy.trans_lt (by norm_num))
      hVi hVj hL hLowSlope hHiSlope
  dsimp only at hl hr
  rw [hi'] at hl
  rw [hj'] at hr
  refine ⟨m₁,m₂,hm₁,hm₁',hm₂,?_,?_⟩
  · have he : m-u*h = f*c*h := by rw [hmx]; ring
    simpa only [G,he,mul_assoc] using hl
  · simpa only [G,hwidth,mul_assoc] using hr

end Chord.AnalyticKernel
