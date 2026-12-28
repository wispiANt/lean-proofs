module

public import Chord.KernelDerivatives
public import Chord.KernelIntegrationIdentity

@[expose] public section

/-! The parameter derivatives of the weight used for the chord
level curve. This is the pointwise input for differentiating its
half-line integrals. -/

namespace Chord.AnalyticKernel

noncomputable def curveDenominator (d : ℕ) (μ V s : ℝ) : ℝ :=
  1+V/(d : ℝ)*g μ s

noncomputable def curveWeight (d : ℕ) (μ δ V s : ℝ) : ℝ :=
  Real.exp ((1-μ-δ)*s)/(curveDenominator d μ V s)^(d+1)

noncomputable def curveTau (d : ℕ) (μ V s : ℝ) : ℝ :=
  g μ s/curveDenominator d μ V s

theorem g_nonneg (μ s : ℝ) : 0 ≤ g μ s := by
  rcases eq_or_ne s 0 with rfl | h
  · simp [g]
  · exact (g_pos μ h).le

theorem curveDenominator_pos (d : ℕ) (μ s : ℝ) {V : ℝ} (hV : 0 ≤ V) :
    0 < curveDenominator d μ V s := by
  unfold curveDenominator
  have := g_nonneg μ s
  positivity

theorem curveWeight_pos (d : ℕ) (μ δ s : ℝ) {V : ℝ} (hV : 0 ≤ V) :
    0 < curveWeight d μ δ V s :=
  div_pos (Real.exp_pos _) (pow_pos (curveDenominator_pos d μ s hV) _)

theorem hasDerivAt_curveWeight_parameters {d : ℕ} (hd : d ≠ 0) {s t : ℝ}
    {m δ V : ℝ → ℝ} {m' δ' V' : ℝ}
    (hm : HasDerivAt m m' t) (hδ : HasDerivAt δ δ' t) (hV : HasDerivAt V V' t)
    (hV₀ : 0 ≤ V t) :
    HasDerivAt (fun r => curveWeight d (m r) (δ r) (V r) s)
      (curveWeight d (m t) (δ t) (V t) s *
        (-(m'+δ')*s-(1+1/(d : ℝ))*
          (V'*g (m t) s-V t*m'*g₁ (m t) s)/curveDenominator d (m t) (V t) s)) t := by
  let N (r : ℝ) := curveDenominator d (m r) (V r) s
  let n' : ℝ := (V'*g (m t) s-V t*m'*g₁ (m t) s)/(d : ℝ)
  have hN₀ : 0 < N t := curveDenominator_pos d (m t) s hV₀
  have hg : HasDerivAt (fun r => g (m r) s) (-g₁ (m t) s*m') t :=
    (hasDerivAt_g_mean (m t) s).comp t hm
  have hN : HasDerivAt N n' t := by
    have h := ((hV.div_const (d : ℝ)).mul hg).const_add 1
    convert h using 1
    · rfl
    · unfold n'
      ring
  have he : HasDerivAt (fun r => Real.exp ((1-m r-δ r)*s))
      (Real.exp ((1-m t-δ t)*s)*(-(m'+δ')*s)) t := by
    have h := (((hm.const_sub 1).sub hδ).mul_const s).exp
    convert h using 1
    simp only [Pi.sub_apply]
    ring
  have hh := he.div (hN.pow (d+1)) (pow_ne_zero _ hN₀.ne')
  convert hh using 1
  · rfl
  · have hpow : N t^(d+1)=N t^d*N t := pow_succ _ _
    have hD : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    simp only [Nat.add_sub_cancel,Nat.cast_succ,Pi.pow_apply,hpow]
    change Real.exp ((1-m t-δ t)*s)/(N t^d*N t) *
        (-(m'+δ')*s-(1+1/(d : ℝ))*
          (V'*g (m t) s-V t*m'*g₁ (m t) s)/N t) = _
    unfold n'
    field_simp [hN₀.ne',hD,pow_ne_zero _ hN₀.ne']

theorem hasDerivAt_curveWeight_argument {d : ℕ} (hd : d ≠ 0) (m δ s : ℝ)
    {V : ℝ} (hV : 0 ≤ V) :
    HasDerivAt (curveWeight d m δ V)
      ((1-m-δ)*curveWeight d m δ V s-(1+1/(d : ℝ))*V*
        integrand m s*curveWeight d m δ V s/curveDenominator d m V s) s := by
  let N := curveDenominator d m V
  have hN₀ : 0 < N s := curveDenominator_pos d m s hV
  have hN : HasDerivAt N (V/(d : ℝ)*integrand m s) s :=
    ((hasDerivAt_g m s).const_mul (V/(d : ℝ))).const_add 1
  have he := ((hasDerivAt_id s).const_mul (1-m-δ)).exp
  have hh := he.div (hN.pow (d+1)) (pow_ne_zero _ hN₀.ne')
  convert hh using 1
  · rfl
  · simp only [id_eq,mul_one,Nat.add_sub_cancel,Nat.cast_succ,Pi.pow_apply,pow_succ (N s) d]
    change (1-m-δ)*(Real.exp ((1-m-δ)*s)/(N s^d*N s))-
      (1+1/(d : ℝ))*V*integrand m s*(Real.exp ((1-m-δ)*s)/(N s^d*N s))/N s = _
    field_simp [hN₀.ne',Nat.cast_ne_zero.mpr hd,pow_ne_zero _ hN₀.ne']

end Chord.AnalyticKernel
