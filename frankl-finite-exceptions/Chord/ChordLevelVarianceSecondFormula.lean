module

public import Chord.ChordVarianceArgumentDerivative
public import Chord.ChordVarianceTauDerivative
public import Chord.ChordLevelSecondDifferentiability

@[expose] public section

/-! The second variance derivative as the derivative of the quotient
of the signed first moments. -/

open Set MeasureTheory Filter
open scoped Topology

namespace Chord.AnalyticKernel

noncomputable def signedHalfFunction (F : ℝ → ℝ) (L : ℝ) : ℝ :=
  (∫ a in Ioi 0, F a)-L*(∫ a in Ioi 0, F (-a))

theorem hasDerivAt_finiteChordLevel_varianceSlope {d : ℕ} (hd : 0 < d) {m V L : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (hV : 0 < V) (hL : 0 < L) :
    let δ := chordLevelDeficit d m (V/(d : ℝ)) L
    let p : CurveParameters := (m,δ,V)
    let D := levelDifferential d L m V (0,1)
    let τ := curveTau d m V
    let T := curveWeight d m δ V
    let S := curveSlope d m δ V 0 D 1
    let A := curveSignedIntegral d p L id
    let A' := signedHalfFunction (fun s => s*S s) L
    let B' := signedHalfFunction (fun s => τ s*S s-(1/(d : ℝ))*(τ s)^2*T s) L
    HasDerivAt (fun v => levelDifferential d L m v (0,1))
      ((-(1+1/(d : ℝ))*B'-D*A')/A) V := by
  intro δ p D τ T S A A' B'
  let G (v : ℝ) := chordLevelDeficit d m (v/(d : ℝ)) L
  let C : ℝ := 1+1/(d : ℝ)
  let P (v : ℝ) : CurveParameters := (m,G v,v)
  let F (v : ℝ) := curveSignedIntegral d (P v) L id
  let B (v : ℝ) := curveSignedIntegral d (P v) L (curveTau d m v)
  have hv : 0 < V/(d : ℝ) := div_pos hV (Nat.cast_pos.mpr hd)
  have hp : p ∈ curveParameterDomain d := ⟨hm,(chordLevelDeficit_spec hd hm hv hL).1,hV⟩
  have hG : HasDerivAt G D V := by
    have h := (hasStrictFDerivAt_finiteChordLevel hd hm hV hL).hasFDerivAt
    have hi : HasDerivAt (fun v : ℝ => (m,v)) (0,1) V := (hasDerivAt_const V m).prodMk (hasDerivAt_id V)
    exact h.comp_hasDerivAt V hi
  have hf₀ := hasDerivAt_halfIntegral_argument_variancePath hd hp (σ := 1) (by norm_num) hG
  have hf₁ := hasDerivAt_halfIntegral_argument_variancePath hd hp (σ := -1) (by norm_num) hG
  have hF : HasDerivAt F A' V := by
    have h := hf₀.sub (hf₁.const_mul L)
    convert h using 1
    · funext v
      unfold F curveSignedIntegral P
      simp only [Pi.sub_apply,one_mul,neg_one_mul,id_eq]
      congr 1 <;> simp only [mul_comm (curveWeight d m (G v) v _)]
    · simp only [A',signedHalfFunction,S,one_mul,neg_one_mul]
      rfl
  have hb₀ := hasDerivAt_halfIntegral_tau_variancePath hd hp (σ := 1) (by norm_num) hG
  have hb₁ := hasDerivAt_halfIntegral_tau_variancePath hd hp (σ := -1) (by norm_num) hG
  have hB : HasDerivAt B B' V := by
    have h := hb₀.sub (hb₁.const_mul L)
    convert h using 1
    · funext v
      unfold B curveSignedIntegral P
      simp only [Pi.sub_apply,one_mul,neg_one_mul,mul_comm (curveWeight d m (G v) v _)]
    · simp only [B',signedHalfFunction,τ,T,S,one_mul,neg_one_mul]
      rfl
  have hA : 0 < A := curveSignedIntegral_identity_pos hd hp hL.le
  have hD : D = -C*B V/A := finiteChordLevel_varianceDerivative_eq hd hm hV hL
  have hdif := ((hB.const_mul (-C)).div hF hA.ne')
  have ht : (-(1+1/(d : ℝ))*B'-D*A')/A =
      (-C*B'*(F V)-(-C*B V)*A')/(F V)^2 := by
    change (-C*B'-D*A')/A = _
    rw [show F V = A from rfl,hD]
    field_simp [hA.ne'] <;> ring
  rw [ht]
  apply hdif.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hV] with v hv'
  exact finiteChordLevel_varianceDerivative_eq hd hm hv' hL

end Chord.AnalyticKernel
