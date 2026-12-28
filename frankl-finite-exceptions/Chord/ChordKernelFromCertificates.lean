module

public import Chord.ChordClosingMeanCertificates
public import Chord.ChordClosingVarianceGeometry
public import Chord.ChordClosingAlphaGeometry
public import Chord.ChordClosingBetaGeometry
public import Chord.ChordFiniteClosingStep

@[expose] public section

/-! Reduce the finite kernel condition to the mean and curvature
certificates on their stated ranges. -/

open Set

namespace Chord.AnalyticKernel

set_option maxHeartbeats 3000000 in
theorem chordKernelCondition_of_range_certificates
    (hMean : ∀ d ≥ 7, ∀ L > 0, ChordClosingMeanEstimates d L)
    (hVariance : ∀ d ≥ 7, ChordVarianceRangeEstimates d) : ChordKernelCondition := by
  intro n k hd hk₀ hk f p hf hp d u v x m₀ δ V₀ hfmu hV₀ hAlt
  let h := (d : ℝ)⁻¹
  let c := v-u
  let m := x*h
  let s := u*h
  let b := c*h
  let w := s+b
  let D := 1-2*s-b
  let Vi := u*(1-s)
  let Vj := v*(1-v*h)
  let L := p/(1-p)
  let δ₀ := u-k
  let δ₁ := v-(k+1 : ℕ)
  let qmax := quotaSlopeDecay n k u*(f*c)/2
  let q := if δ = 1 then 0 else if k = 1 then qmax else 0
  let e := f*(1-b)-2*s-(1-f)*q
  let Vhat := Vi+f*c*e
  let Vcap := (d : ℝ)*V₀
  let G (V : ℝ) := chordLevelDeficit d m (V/(d : ℝ)) L
  have hd₀ : 0 < d := Nat.succ_pos n
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd₀
  have hh : 0 < h := inv_pos.mpr hd'
  have hh' : h ≤ 1/7 := by
    simpa only [h,one_div] using
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 7) (show (7 : ℝ) ≤ d by exact_mod_cast hd)
  have hm₀ : m₀ = m := by unfold m m₀ h; rw [div_eq_mul_inv]
  have hfmu' : f*(1+h) > 2*m := by simpa only [hm₀,h,one_div] using hfmu
  have hAlt' : (2/3 < δ ∧ δ ≤ 1 ∧ 1 ≤ c) ∨ δ = 1 :=
    hAlt.imp (fun z => ⟨z.1,z.2.1.le,z.2.2.1⟩) id
  have hδlo : (2/3 : ℝ) < δ := hAlt'.elim And.left (fun he => he ▸ by norm_num)
  have hδhi : δ ≤ 1 := hAlt'.elim (fun z => z.2.1) le_of_eq
  have hx : x = u+f*c := by unfold x c; ring
  have hmS : m = s+f*b := by unfold m s b; rw [hx]; ring
  have hδE : δ = δ₀+f*(c-1) := by unfold δ δ₀; rw [hx]; ring
  have hδ₁E : δ₁ = δ₀+c-1 := by unfold δ₁ δ₀ c; push_cast; ring
  have hwE : w = v*h := by unfold w s b c; ring
  have hL : 0 < L := div_pos hp.1 (sub_pos.mpr hp.2)
  have hk' : k < d := by dsimp [d]; omega
  have hk'' : k+1 < d := by dsimp [d]; omega
  have hu := binQuantile_spec hk' hp
  have hv := binQuantile_spec hk'' hp
  have hVcap : 0 < Vcap := mul_pos hd' hV₀
  have hVcapE : Vcap/(d : ℝ) = V₀ := by unfold Vcap; exact mul_div_cancel_left₀ _ hd'.ne'
  obtain ⟨hc,hm,hD,hVi,hVjE,_,_,hqmax,hCap⟩ :=
    chord_closing_geometry hd hk₀ hk hf hp hfmu hAlt'
  change c ∈ Icc (91/100) (11/10) at hc
  change m₀ ∈ Ioo 0 (1/2) at hm
  rw [hm₀] at hm
  change 0 < 1-2*u*(1/(d : ℝ))-c*(1/(d : ℝ)) at hD
  have hD' : 0 < D := by simpa only [D,s,b,h,one_div,mul_assoc] using hD
  have hVi' : 0 < Vi := by simpa only [Vi,s,h,one_div] using hVi
  have hVj' : Vi+c*D = Vj := by simpa only [Vi,s,b,D,Vj,h,one_div,mul_assoc] using hVjE
  have hc₀ : 0 < c := (by norm_num : (0 : ℝ) < 91/100).trans_le hc.1
  have hViVj : Vi < Vj := by rw [← hVj']; exact lt_add_of_pos_right _ (mul_pos hc₀ hD')
  have hql : q ∈ Icc 0 qmax := by
    change 0 ≤ qmax at hqmax
    unfold q
    split
    · exact ⟨le_rfl,hqmax⟩
    · split
      · exact ⟨hqmax,le_rfl⟩
      · exact ⟨le_rfl,hqmax⟩
  have hvBounds := hCap q hql
  have hVbounds : Vcap ≤ Vhat ∧ Vhat ≤ Vj := by
    have hv' : Vcap ≤ Vhat ∧ Vhat ≤ Vi+c*D := by
      simpa only [Vcap,V₀,Vhat,Vi,s,e,b,D,h,one_div,mul_assoc] using hvBounds
    exact ⟨hv'.1,hv'.2.trans_eq hVj'⟩
  obtain ⟨_,hvhalf,_,_⟩ := chord_spacing_ranges hd hk₀ hk hf hp
    (by simpa only [m,mul_assoc] using hfmu') hAlt'
  change 2*v ≤ (d : ℝ) at hvhalf
  have hw : w ≤ 1/2 := by
    rw [hwE]
    have hn := mul_le_mul_of_nonneg_right hvhalf hh.le
    rw [mul_assoc,show (d : ℝ)*h = 1 from mul_inv_cancel₀ hd'.ne'] at hn
    linarith only [hn]
  obtain ⟨hu₀,_,_,hδ₀r,hδ₁r,_,_,hFloor,hVjcap⟩ :=
    chord_closing_deficit_geometry hd hk₀ hk hf hp (by simpa only [m,mul_assoc] using hfmu') hAlt'
  change 5/3 ≤ u at hu₀
  change δ₀ ∈ Ioc (2/3) (109/100) at hδ₀r
  change 2/3 < δ₁ at hδ₁r
  change (1+δ₀)*(1-m)+(109/100)*m^2 ≤ Vi at hFloor
  change Vj/(d : ℝ) ≤ chordRangeVarianceCap m at hVjcap
  obtain ⟨hGi,hGj,m₁,m₂,hm₁,hm₁',hm₂,hi,hj⟩ :=
    chord_closing_mean_secants hd hk₀ hk hf hp
      (by simpa only [m,mul_assoc] using hfmu') hAlt' (hMean d hd L hL)
  change G Vi ≤ δ₀ at hGi
  change G Vj ≤ 138/125 at hGj
  change 458/1000-(23/100)*δ₀-(8/100)*(v*h) ≤ m₁ at hm₁
  change m₂ ≤ 39/100-(2/100)*min δ₁ 1+(11/100)*(v*h) at hm₂
  change G Vi = δ₀-m₁*f*c*h at hi
  change G Vj = δ₁+m₂*(1-f)*c*h at hj
  have hm₁₀ : 0 ≤ m₁ := by rw [← hwE] at hm₁; linarith only [hm₁,hδ₀r.2,hw]
  have hs : 0 < s := mul_pos hu.1.1 hh
  have hs₁ : s < 1/2 := by unfold w at hw; linarith only [hw,mul_pos hc₀ hh]
  have hVi₅ : 5/6 ≤ Vi := by
    unfold Vi
    calc
      _ = (5/3 : ℝ)*(1/2) := by norm_num
      _ ≤ _ := mul_le_mul hu₀ (by linarith only [hs₁]) (by norm_num) (by linarith only [hu₀])
  have hFloor' : lowerEOriginVariance m (G Vi) ≤ Vi := by
    unfold lowerEOriginVariance
    have h := mul_le_mul_of_nonneg_right (add_le_add_right hGi 1)
      (show 0 ≤ 1-m by linarith only [hm.2])
    linarith only [h,hFloor]
  obtain ⟨hPoint,hSec⟩ := chord_closing_variance_from_range_estimates hd₀ hm hL hVi₅ hViVj.le
    hVjcap (hVariance d hd) hFloor' hGj
  rw [hm₀]
  apply le_of_not_gt
  intro hAbove
  have hViCap (hc₁ : 1 ≤ c) : Vi < Vcap := by
    apply lt_of_not_ge
    intro hCapSmall
    have hδge : δ₀ ≤ δ := by
      rw [hδE]
      exact le_add_of_nonneg_right (mul_nonneg hf.1.le (sub_nonneg.mpr hc₁))
    have hμ : u/(d : ℝ) ≤ m := by
      rw [div_eq_mul_inv]
      change s ≤ m
      rw [hmS]
      exact le_add_of_nonneg_right (mul_nonneg hf.1.le (mul_nonneg hc₀.le hh.le))
    have hV : V₀ ≤ u/(d : ℝ)*(1-u/(d : ℝ)) := by
      apply (mul_le_mul_iff_of_pos_left hd').mp
      rw [← mul_assoc,(mul_div_cancel₀ _ hd'.ne')]
      simpa only [Vcap,Vi,s,h,div_eq_mul_inv] using hCapSmall
    have hLeft : δ = 1 ∨
        δ/(d : ℝ)*(1-δ/(d : ℝ)) ≤ V₀ ∧ δ/(d : ℝ) ≤ m ∧ binCDF d 0 (δ/(d : ℝ)) ≤ p := by
      refine hAlt.elim (fun z => Or.inr ⟨z.2.2.2.2.le,?_,z.2.2.2.1⟩) Or.inl
      have hδx : δ ≤ x := by unfold δ; linarith only [Nat.cast_nonneg (α := ℝ) k,hf.1]
      exact mul_le_mul_of_nonneg_right hδx hh.le
    exact hAbove.not_ge (chordTiltRatio_le_below_lower_quantile hk hu.1.1 hu.1.2 hμ
      (hm.2.trans (by norm_num)) (by linarith only [hδ₀r.1]) hδge hδhi hδlo hu.2 hp.2 hV₀ hV hLeft)
  have hJump : (Vi < Vcap ∧ G Vi ≤ δ) ∨ δ = 1 := by
    by_cases hδone : δ = 1
    · exact Or.inr hδone
    · have hC : 1 ≤ c := (hAlt'.resolve_right hδone).2.2
      exact Or.inl ⟨hViCap hC,hGi.trans (by
        rw [hδE]
        exact le_add_of_nonneg_right (mul_nonneg hf.1.le (sub_nonneg.mpr hC)))⟩
  have hePos (hC : 1 ≤ c) : 0 ≤ e := by
    have he' := (hViCap hC).trans_le hVbounds.1
    unfold Vhat at he'
    exact nonneg_of_mul_nonneg_right (show 0 ≤ (f*c)*e by linarith only [he']) (mul_pos hf.1 hc₀)
  let θ := if Vi ≤ Vhat then (Vhat-Vi)*Vj/(Vhat*c*D) else 0
  let γ := (f-θ)/(f*(1-f))
  let X := (c-1)/b+(1-f)*m₂+f*m₁
  have hX : X = (G Vj-G Vi)/b := by
    rw [hi,hj,hδ₁E]
    unfold X b
    field_simp [hc₀.ne',hh.ne']
    ring
  have hE (E : ℝ) (hE : E ≤ lowerEBound m (G Vi)) (hE₀ : 0 < E) :
      E*D/(w*(1-w)) ≤ X := by
    have hs := hSec (hE₀.trans_le hE)
    have hs' := (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hE (hVi'.trans hViVj).le) (sub_nonneg.mpr hViVj.le)).trans hs
    rw [← hVj',add_sub_cancel_left] at hs'
    have hb : 0 < b := mul_pos hc₀ hh
    have hVw : Vj*h = w*(1-w) := by unfold Vj; rw [hwE]; ring
    rw [hX,← hVw]
    apply (le_div_iff₀ hb).mpr
    calc
      _ = E/Vj*(c*D) := by unfold b; field_simp [hh.ne',(hVi'.trans hViVj).ne']
      _ ≤ _ := by simpa only [hVj'] using hs'
  have hLower : -(38/100)+472/1000*δ₀+155/1000*s-317/1000*b ≤ lowerEBound m (G Vi) := by
    rw [hi,hmS]
    unfold lowerEBound
    have ht := mul_nonneg (sub_nonneg.mpr hm₁'.le) (mul_nonneg hf.1.le (mul_nonneg hc₀.le hh.le))
    have ht' := mul_le_of_le_one_left (mul_nonneg hc₀.le hh.le) hf.2.le
    dsimp [b] at *
    nlinarith only [ht,ht']
  have heVi : 0 ≤ e ↔ Vi ≤ Vhat := by
    unfold Vhat
    constructor
    · intro he
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hf.1.le hc₀.le) he)
    · intro he
      exact nonneg_of_mul_nonneg_right (show 0 ≤ (f*c)*e by linarith only [he]) (mul_pos hf.1 hc₀)
  have hθ : 0 ≤ θ := by
    unfold θ
    split
    · rename_i h
      have hv := hVi'.trans_le h
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr h) (hVi'.trans hViVj).le)
        (mul_nonneg (mul_nonneg hv.le hc₀.le) hD'.le)
    · exact le_rfl
  have hγcap : γ ≤ 1/(1-f) := by
    unfold γ
    apply (div_le_iff₀ (mul_pos hf.1 (sub_pos.mpr hf.2))).mpr
    have h : 1/(1-f)*(f*(1-f)) = f := by field_simp [sub_ne_zero.mpr hf.2.ne']
    rw [h]
    linarith only [hθ]
  let t := c*e/Vi
  have hΓ : γ = if 0 ≤ e then ((1-b+q)/D-t)/(1+f*t) else 1/(1-f) := by
    by_cases he : 0 ≤ e
    · have hv := heVi.mp he
      have hDNorm : 0 < 1-2*u*h-c*h := by simpa only [D,s,b,mul_assoc] using hD'
      have hvNorm : u*(1-u*h) ≤ u*(1-u*h)+f*c*(f*(1-c*h)-2*u*h-(1-f)*q) := by
        simpa only [Vi,Vhat,e,b,s,mul_assoc] using hv
      have hvjNorm : u*(1-u*h)+f*c*(f*(1-c*h)-2*u*h-(1-f)*q) ≤ u*(1-u*h)+c*(1-2*u*h-c*h) := by
        simpa only [Vi,Vhat,e,b,s,D,mul_assoc] using hVbounds.2.trans_eq hVj'.symm
      have hre := chord_reciprocal_interpolation_gamma hc₀ hf.1 hf.2 hVi' hDNorm hvNorm hvjNorm
      have heq := hre.2.2.2
      have ht := chord_closing_gamma_fraction_eq (b := b) (q := q) (c := c) (f := f) hD'.ne' hVi'.ne' (hVcap.trans_le hVbounds.1).ne'
      rw [ite_eq_left he]
      change γ = ((1-b+q)/D-t)/(1+f*t)
      rw [← ht]
      simpa only [γ,θ,ite_eq_left hv,← hVj',Vi,Vhat,e,D,b,s,mul_assoc] using heq
    · have hv : ¬ Vi ≤ Vhat := fun hv => he (heVi.mpr hv)
      rw [ite_eq_right he]
      unfold γ θ
      rw [ite_eq_right hv,sub_zero]
      field_simp [hf.1.ne',sub_ne_zero.mpr hf.2.ne']
  have hClosing : m₂-m₁ ≤ γ*X := by
    let ω := 1/u
    have hω : 0 < ω := div_pos zero_lt_one hu.1.1
    have hsω : s*ω = h := by unfold s ω; field_simp [hu.1.1.ne']
    have hViω : (1-s)/ω = Vi := by unfold Vi ω; field_simp [hu.1.1.ne']
    have htω : c*ω*e/(1-s) = t := by unfold t; rw [← hViω]; field_simp [hω.ne',show 1-s ≠ 0 by linarith only [hs₁]] <;> ring
    by_cases hδone : δ = 1
    · have hq : q = 0 := ite_eq_left hδone
      have hδ₀E : δ₀ = 1-f*(c-1) := by linarith only [hδone,hδE]
      have hδ₁E' : δ₁ = 1+(1-f)*(c-1) := by nlinarith only [hδ₁E,hδ₀E]
      have hOmegaAbove : 1 ≤ c → ω ≤ 17/32 := by
        intro hC
        apply (div_le_iff₀ hu.1.1).mpr
        have hh := mul_le_mul_of_nonneg_right hf.2.le (sub_nonneg.mpr hC)
        have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk₀
        dsimp [δ₀] at hδ₀E
        linarith only [hδ₀E,hh,hc.2,hk₁]
      have hOmegaBelow : c < 1 → ω ≤ 1/2 := by
        intro hC
        apply (div_le_iff₀ hu.1.1).mpr
        have hh := mul_nonpos_of_nonneg_of_nonpos hf.1.le (sub_nonpos.mpr hC.le)
        have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk₀
        dsimp [δ₀] at hδ₀E
        linarith only [hδ₀E,hh,hk₁]
      have H := chord_closing_beta_from_geometry (m₂ := m₂) (γ := γ) (X := X) hs hω hc hf hm₁₀ hγcap hOmegaAbove hOmegaBelow
      have hγ' : γ = (if 0 ≤ e then ((1-b)/D-t)/(1+f*t) else 1/(1-f)) := by rwa [hq,add_zero] at hΓ
      have heq : f*(1-b)-2*s = e := by unfold e; rw [hq,mul_zero,sub_zero]
      have ht' : c*ω*(f*(1-b)-2*s)/(1-s) = t := by rw [heq,htω]
      dsimp only at H
      rw [hsω,heq,htω,← hδ₀E,← hδ₁E'] at H
      exact H hh' hw (by simpa only [hmS] using hfmu') hePos hγ' rfl
        (by simpa only [show s+c*h = v*h from hwE] using hm₁)
        (by simpa only [show s+c*h = v*h from hwE] using hm₂) (hE _ hLower)
    · have hC : 1 ≤ c := (hAlt'.resolve_right hδone).2.2
      have hδR := chord_deficit_range_of_slope_ge_one hk (Ioo_subset_Ico_self hf) hp hC hδlo hδhi
      have hδ₀' : δ₀ ∈ Icc (2/3 : ℝ) 1 := ⟨hδR.1.le,hδR.2.1⟩
      have hδ₁' : δ₀ ≤ δ₁ := by rw [hδ₁E]; linarith only [hC]
      let rankOne := decide (k = 1)
      have hRankOne : rankOne = true → ω = 1/(1+δ₀) := by
        intro h
        have hk₁ : k = 1 := of_decide_eq_true h
        have he : u = 1+δ₀ := by unfold δ₀; rw [hk₁]; push_cast; ring
        unfold ω
        rw [← he]
      have hRankTwo : rankOne = false → ω ≤ 1/(2+δ₀) ∧ s < 1/3 := by
        intro h
        have hk₁ : k ≠ 1 := of_decide_eq_false h
        have hk₂ : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
        have huL : 2+δ₀ ≤ u := by unfold δ₀; linarith only [hk₂]
        have hdL : 3*(k : ℝ)+4 ≤ d := by exact_mod_cast hδR.2.2
        refine ⟨one_div_le_one_div_of_le (by linarith only [hδ₀'.1]) huL,?_⟩
        have huU : u ≤ k+1 := by unfold δ₀ at hδ₀'; linarith only [hδ₀'.2]
        change u*(d : ℝ)⁻¹ < 1/3
        rw [← div_eq_mul_inv]
        exact (div_lt_iff₀ hd').mpr (by linarith only [hdL,huU])
      have hqEq : (if rankOne then f*((δ₀-s)*c/(2*Vi)) else 0) = q := by
        unfold q rankOne
        rw [ite_eq_right hδone]
        simp only [decide_eq_true_eq]
        split
        · have hdecay : quotaSlopeDecay n k u = (δ₀-s)/Vi := by
            unfold quotaSlopeDecay δ₀ Vi s h
            rw [Nat.cast_sub hk.le]
            have hden : (n+1 : ℕ)-u ≠ (0 : ℝ) := sub_ne_zero.mpr hu.1.2.ne'
            have hv : (d : ℝ)-u ≠ 0 := hden
            field_simp [hu.1.1.ne',hden,hv,hd'.ne']
            dsimp only [d]
            push_cast
            ring
          rw [show qmax = quotaSlopeDecay n k u*(f*c)/2 from rfl,hdecay]
          ring
        · rfl
      have H := chord_closing_alpha_from_geometry rankOne (m₂ := m₂) (γ := γ) (X := X) hs hω ⟨hC,hc.2⟩ hδ₀' hδ₁' hf hm₁₀ hγcap
      dsimp only at H
      rw [hsω,hViω,hqEq] at H
      exact H hw hh' (hePos hC) hRankOne hRankTwo
        (hΓ.trans (ite_eq_left (hePos hC))) rfl
        (by simpa only [show s+c*h = v*h from hwE] using hm₁)
        (by simpa only [show s+c*h = v*h from hwE] using hm₂) (hE _ hLower)
  have hResult := finiteChordLevel_le_quota_of_closing hd₀ hm hL hc₀ hf hVcap
    (u := u) (c := c) (q := q) (δ₀ := δ₀) (m₁ := m₁) (m₂ := m₂)
  have h' : G Vcap ≤ δ := by
    rw [hδE]
    apply hResult
    · simpa only [h,one_div,Vi,s] using hVi'
    · simpa only [h,one_div,D,s,b,mul_assoc] using hD'
    · simpa only [h,one_div,Vhat,Vi,s,e,b,mul_assoc] using hVbounds.1
    · simpa only [h,one_div,Vhat,Vi,s,e,b,D,mul_assoc,hVj'] using hVbounds.2
    · simpa only [h,one_div,Vi,s,← hδE] using hJump
    · simpa only [h,one_div,Vi,s,G,mul_assoc] using hi
    · have hj' : G Vj = δ₀+c-1+m₂*(1-f)*c*h := by
        rw [hj,hδ₁E]
      simp only [one_div,mul_assoc]
      change G (Vi+c*D) = δ₀+c-1+m₂*((1-f)*(c*h))
      rw [hVj']
      simpa only [mul_assoc] using hj'
    · intro z hz hz'
      have hzr : z ∈ Ioo Vi Vj := by
        simpa only [h,one_div,Vi,s,D,b,mul_assoc,hVj'] using hz
      exact hPoint z ⟨hzr.1.le,hzr.2.le⟩ hz'
    · simpa only [γ,θ,X,b,h,one_div,Vhat,Vi,s,e,D,hVj',mul_assoc] using hClosing
  have hδDomain : δ ∈ curveDeficitInterval d m := by
    unfold curveDeficitInterval
    exact ⟨(mul_neg_of_neg_of_pos (neg_neg_of_pos hd') (by linarith only [hm.2])).trans
      (by linarith only [hδlo]),hδhi.trans_lt (lt_add_of_pos_right _ (mul_pos hd' hm.1))⟩
  have hFin : G Vcap = chordLevelDeficit d m V₀ L := by unfold G; rw [hVcapE]
  exact hAbove.not_ge ((chordLevelDeficit_le_iff hd₀ ⟨hm.1,hm.2.trans (by norm_num)⟩
    hV₀ hL hδDomain).mp (hFin ▸ h'))

theorem chordKernelCondition_of_pointwise_range_certificates
    (hMean : ∀ d ≥ 7, ChordMeanSlopeRangeCertificates d)
    (hVariance : ∀ d ≥ 7, ChordVarianceRangeEstimates d) : ChordKernelCondition :=
  chordKernelCondition_of_range_certificates
    (fun d hd L hL => chordClosingMeanEstimates_of_range_certificates
      ((by decide : 0 < 7).trans_le hd) hL (hMean d hd)) hVariance

end Chord.AnalyticKernel
