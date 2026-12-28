module

public import Chord.ChordLevelVarianceSlope
public import Chord.ChordRatioVarianceSign

@[expose] public section

/-! Match the two half-line moments using their common kernel value. -/

open Set MeasureTheory

namespace Chord.AnalyticKernel

theorem halfLineParameter_pos (pos : Bool) {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    0 < (if pos then 1-m else m) := by
  cases pos
  · exact hm.1
  · exact sub_pos.mpr hm.2

theorem curve_tau_power_halfLine_change (pos : Bool) {d k : ℕ} {m δ V : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) :
    let σ : ℝ := if pos then 1 else -1
    let α := if pos then 1-m else m
    let q := if pos then 1-δ else δ
    let ha : 0 < α := halfLineParameter_pos pos hm
    let v := V/(d : ℝ)
    (∫ a in Ioi (0 : ℝ), curveWeight d m δ V (σ*a)*(curveTau d m V (σ*a))^k) =
      ∫ t in Ioi (0 : ℝ), (t/(1+v*t))^k*(ratioWeight d v t*kernelDensity ha q t) := by
  intro σ α q ha v
  let W (t : ℝ) := (t/(1+v*t))^k*ratioWeight d v t
  let H (a : ℝ) := Real.exp ((α+q-1)*a)
  have hK (a : ℝ) : g m (σ*a) = halfKernel α a := by
    cases pos
    · simpa only [σ,α,Bool.false_eq_true,ite_false,neg_one_mul] using (halfKernel_eq_g_neg m a).symm
    · simpa only [σ,α,ite_true,one_mul] using (halfKernel_eq_g_pos m a).symm
  have he (a : ℝ) : (1-m-δ)*(σ*a) = (α+q-1)*a := by
    cases pos <;>
      simp only [σ,α,q,Bool.false_eq_true,ite_false,ite_true,neg_one_mul,one_mul] <;> ring
  have h : (∫ a in Ioi (0 : ℝ), W (halfKernel α a)*H a) =
      ∫ t in Ioi (0 : ℝ), W t*H (halfKernelInverse ha t)/halfKernelSlope α (halfKernelInverse ha t) :=
    integral_halfKernel_change ha H W
  refine Eq.trans ?_ (h.trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro a _
    unfold curveWeight curveTau curveDenominator W H ratioWeight
    change Real.exp ((1-m-δ)*(σ*a))/(1+v*g m (σ*a))^(d+1)*
      (g m (σ*a)/(1+v*g m (σ*a)))^k = _
    rw [hK,he]
    ring
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    unfold W H kernelDensity
    ring

theorem curveSignedIntegral_tau_lt_zero {d : ℕ} (hd : 0 < d) {m V L : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) (1/2)) (hV : 0 < V) (hL : 0 < L)
    (hδ : 1-m ≤ chordLevelDeficit d m (V/(d : ℝ)) L) :
    let δ := chordLevelDeficit d m (V/(d : ℝ)) L
    0 > curveSignedIntegral d (m,δ,V) L (curveTau d m V) := by
  intro δ
  let v := V/(d : ℝ)
  have hv : 0 < v := div_pos hV (Nat.cast_pos.mpr hd)
  have hm₁ : m < 1 := hm.2.trans (by norm_num)
  have hm' : m ∈ Ioo (0 : ℝ) 1 := ⟨hm.1,hm₁⟩
  obtain ⟨hp,hLevel⟩ := chordLevelDeficit_spec hd hm' hv hL
  have hp₀ : 1-m+(1-δ)-1 < ((d+1 : ℕ) : ℝ)*(1-m) := by
    have h := hp.1
    push_cast
    linarith only [h]
  have hn₀ : m+δ-1 < ((d+1 : ℕ) : ℝ)*m := by
    have h := hp.2
    push_cast
    linarith only [h]
  have h := common_tau_signed_integral_lt_zero hm.1 hm.2 hv hδ hp₀ hn₀ hLevel
  let τ (t : ℝ) := t/(1+v*t)
  let W := ratioWeight d v
  let P := kernelDensity (sub_pos.mpr hm₁) (1-δ)
  let N := kernelDensity hm.1 δ
  have hP := curve_tau_power_halfLine_change true (d := d) (k := 1) (δ := δ) (V := V) hm'
  have hN := curve_tau_power_halfLine_change false (d := d) (k := 1) (δ := δ) (V := V) hm'
  simp only [ite_true,one_mul,pow_one] at hP
  simp only [Bool.false_eq_true,ite_false,neg_one_mul,pow_one] at hN
  unfold curveSignedIntegral
  change (∫ a in Ioi 0, curveWeight d m δ V a*curveTau d m V a)-
    L*(∫ a in Ioi 0, curveWeight d m δ V (-a)*curveTau d m V (-a)) < 0
  rw [hP,hN]
  change (∫ t in Ioi 0, τ t*(W t*P t))-L*(∫ t in Ioi 0, τ t*(W t*N t)) < 0
  have hIP := common_tau_integrable hv (kernelDensity_weight_integrable (sub_pos.mpr hm₁) hv hp₀)
  have hIN := common_tau_integrable hv (kernelDensity_weight_integrable hm.1 hv hn₀)
  have hSplit (t : ℝ) : τ t*(W t*(P t-L*N t)) =
      τ t*(W t*P t)-L*(τ t*(W t*N t)) := by ring
  change (∫ t in Ioi 0, τ t*(W t*(P t-L*N t))) < 0 at h
  simp_rw [hSplit] at h
  rwa [integral_sub hIP (hIN.const_mul L),integral_const_mul] at h

theorem finiteChordLevel_varianceDerivative_pos {d : ℕ} (hd : 0 < d) {m V L : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) (1/2)) (hV : 0 < V) (hL : 0 < L)
    (hδ : 1-m ≤ chordLevelDeficit d m (V/(d : ℝ)) L) :
    0 < levelDifferential d L m V (0,1) := by
  let δ := chordLevelDeficit d m (V/(d : ℝ)) L
  have hm' : m ∈ Ioo (0 : ℝ) 1 := ⟨hm.1,hm.2.trans (by norm_num)⟩
  have hv : 0 < V/(d : ℝ) := div_pos hV (Nat.cast_pos.mpr hd)
  have hp : (m,δ,V) ∈ curveParameterDomain d :=
    ⟨hm',(chordLevelDeficit_spec hd hm' hv hL).1,hV⟩
  have hPos := curveSignedIntegral_identity_pos hd hp hL.le
  have hNeg := curveSignedIntegral_tau_lt_zero hd hm hV hL hδ
  rw [finiteChordLevel_varianceDerivative_eq hd hm' hV hL]
  exact div_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr (by positivity)) hNeg) hPos

end Chord.AnalyticKernel
