module

public import Joined.WindowMerge.AggregateMarginal
public import Joined.WindowMerge.FixedScoreFourth
public import Joined.WindowMerge.PathMixtureIntegral
public import Joined.WindowMerge.PoolUniform
public import Joined.WindowMerge.SharedCutoff
public import Joined.WindowMerge.TiltedLinearTail

@[expose] public section

open MeasureTheory
namespace WindowMerge
attribute [local instance 10000] IsStrictOrderedRing.toCharZero
theorem tilted_score_controls {K M : ℕ} {I O Ω : Type*}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O] [MeasurableSpace Ω]
    [Nonempty (PoolPositions K I O ≃ Fin M)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → ℝ → ℝ)
    (v : Fin M → ℝ) (l m d τ H cl U : ℝ)
    (hM : 12 ≤ M) (hm : 1 ≤ m) (hd : 0 < d) (hτ : 0 ≤ τ) (hH : 0 ≤ H)
    (hcl : 0 < cl) (hl : l = cl*m*d) (hsize : ((K+Fintype.card I : ℕ) : ℝ) = m*d)
    (hsm : m*d < M) (hscore : ∀ i, |v i| ≤ τ) (hcenter : ∑ i, v i = 0)
    (hnorm : d*(∑ i, (v i)^2) = (M : ℝ)-1) (ht : 4*τ ≤ 1)
    (hK : ⌊l+l⌋₊ ≤ K) (hcap : 4*⌊l+l⌋₊ ≤ M)
    (hU : 0 ≤ U) (hz : U ≤ 4*m*H) (hscale : H*τ ≤ cl/64)
    (hscale' : H*τ ≤ 1) (hvariance : 16*H^2 ≤ cl*d)
    (hW : ∀ z, Measurable (fun x => W x z))
    (hlaw : ∀ z, |z| ≤ U → ∀ F : ℝ → ℝ, (∫ x, F (W x z) ∂μ) =
      tiltedPoolExpect (K := K) (I := I) (O := O) v l (-z*d) (fun S => F (∑ i ∈ S, v i))) :
    (∫ x, (W x 0)^4 ∂μ) ≤ 48*Real.exp 4*m^2 ∧
    ∀ z, |z| ≤ U → μ.real {x | |z|/2 ≤ |W x z+z|} ≤
      4*Real.exp (-((|z|/2)^2)/(144*m)) := by
  constructor
  · have he := hlaw 0 (by simpa) (fun y => y^4)
    simp only [neg_zero,zero_mul,tiltedPoolExpect,zero_div,zero_smul,add_zero,Finset.prod_const_one,
      sub_self,mul_zero,Finset.sum_const_zero] at he
    rw [reference_pool_uniform] at he
    have hk : K+Fintype.card I < M := by exact_mod_cast hsize.trans_lt hsm
    have hb := fixed_slice_score_fourth v (K+Fintype.card I) (by simpa) (by simp; omega)
      hcenter τ m d hτ hscore ht hm hd hsize (by simpa)
    rw [Finset.expect_eq_sum_div_card] at hb
    exact he.trans_le hb
  intro z hz'
  have hmeas : MeasurableSet {x | |z|/2 ≤ |W x z+z|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp ((hW z).add_const z))
  have he := hlaw z hz' (fun y => if |z|/2 ≤ |y+z| then (1:ℝ) else 0)
  rw [← integral_indicator_one hmeas]
  simp only [Set.indicator,Set.mem_ofPred_eq,Pi.one_apply]
  exact he.trans_le (tilted_linear_score_tail_scaled (K := K) (I := I) (O := O)
    hM v m d τ z l H cl (|z|/2) (by linarith) hd hτ hH hcl hl hsize hscore hcenter hnorm
    hK hcap (hz'.trans hz) (by positivity) (by linarith) hscale hscale' hvariance)
end WindowMerge
