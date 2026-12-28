module

public import Chord.ChordAffineAverageCorrection
public import Chord.ChordIntegratedVarianceBounds

@[expose] public section

/-! The full pointwise lower- and upper-E inequalities imply the
corresponding derivative bounds through the positive average. -/

open Set MeasureTheory Filter

namespace Chord.AnalyticKernel

theorem curveWeightedAffineCorrection_integrable {d : ℕ} (hd : 0 < d)
    {p : CurveParameters} (hp : p ∈ curveParameterDomain d) (pos : Bool) (A B : ℝ) :
    let σ : ℝ := if pos then 1 else -1
    IntegrableOn (fun a => a*curveWeight d p.1 p.2.1 p.2.2 (σ*a)*
      curveAffineCorrection d p A B (σ*a)) (Ioi 0) := by
  intro σ
  let m := p.1
  let δ := p.2.1
  let V := p.2.2
  let T (a : ℝ) := curveWeight d m δ V (σ*a)
  let H := 1+|δ|
  let C := (d : ℝ)+4
  have hm := hp.1
  have hv := hp.2.2
  have hσ : |σ| = 1 := by cases pos <;> norm_num [σ]
  have harg (a : ℝ) : σ*a = if pos then a else -a := by cases pos <;> simp [σ]
  let C₁ := |A| *C
  let C₂ := |A| *H+|B| *(C+1)
  let C₃ := |B| *H
  have h₁ := integrableOn_curveWeight_power hd hp hσ 1
  have h₂ := integrableOn_curveWeight_power hd hp hσ 2
  have h₃ := integrableOn_curveWeight_power hd hp hσ 3
  have hI : IntegrableOn (fun a => C₁*(a*T a)+C₂*(a^2*T a)+C₃*(a^3*T a)) (Ioi 0) := by
    simp only [pow_one] at h₁
    exact ((h₁.const_mul C₁).add (h₂.const_mul C₂)).add (h₃.const_mul C₃)
  apply hI.mono'
  · have hT : Continuous T := (continuous_curveWeight_arg d m δ hv.le).comp
      (continuous_const.mul continuous_id)
    have hρ : Measurable (kernelRatio m) := measurable_kernelRatio _
    have hJ : Measurable (curveJ m δ) := by unfold curveJ; fun_prop
    have hW : Continuous (curveW d m V) := by
      unfold curveW curveTau
      have hg : Continuous (g m) := continuous_iff_continuousAt.mpr fun s => (hasDerivAt_g m s).continuousAt
      have hN : Continuous (curveDenominator d m V) := by unfold curveDenominator; fun_prop
      exact (hg.div hN (fun s => (curveDenominator_pos d m s hv.le).ne')).const_mul _
    change AEStronglyMeasurable (fun a => a*T a*curveAffineCorrection d p A B (σ*a)) _
    have he (s : ℝ) : curveAffineCorrection d p A B s =
        (A+B * |s|)*(curveW d m V s-(1-curveJ m δ s+kernelRatio m s/s))-B * |kernelRatio m s| := rfl
    simp_rw [he]
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with a ha
    have ha₀ := mem_Ioi.mp ha
    let s := σ*a
    let R := kernelRatio m s
    let J := curveJ m δ s
    let W := curveW d m V s
    have hT₀ : 0 ≤ T a := (curveWeight_pos d m δ s hv.le).le
    have hs : |s| = a := by unfold s; rw [abs_mul,hσ,one_mul,abs_of_pos ha₀]
    have hR : |R| ≤ a := by unfold R s; rw [harg]; exact (kernelRatio_halfLine_bounds pos hm ha₀).1
    have hQ : |R/s| ≤ 1 := by rw [abs_div,hs]; exact (div_le_one ha₀).mpr hR
    have hJ : |J| ≤ 1+H*a := by unfold J s; rw [harg]; exact curveJ_abs_le_linear pos hm ha₀
    have hW := curveW_nonneg_le_dimension hd m s hv.le
    have hΔ : |W-(1-J+R/s)| ≤ C+H*a := by
      have hh := (abs_sub W (1-J+R/s)).trans (add_le_add_right
        ((abs_add_le (1-J) (R/s)).trans (add_le_add (abs_sub 1 J) hQ)) _)
      rw [abs_one,abs_of_nonneg hW.1] at hh
      dsimp [C,W] at *
      linarith only [hh,hW.2,hJ]
    have hA : abs (A+B * |s|) ≤ |A|+|B| *a := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_abs,hs]
    have huv : abs ((A+B * |s|)*(W-(1-J+R/s))-B * |R|) ≤
        (|A|+|B| *a)*(C+H*a)+|B| *a := by
      apply (abs_sub _ _).trans
      rw [abs_mul (A+B * |s|) (W-(1-J+R/s)),abs_mul B |R|,abs_abs]
      exact add_le_add (mul_le_mul hA hΔ (abs_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left hR (abs_nonneg _))
    change ‖a*T a*((A+B * |s|)*(W-(1-J+R/s))-B * |R|)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos ha₀,abs_of_nonneg hT₀]
    exact (mul_le_mul_of_nonneg_left huv (mul_nonneg ha₀.le hT₀)).trans_eq
      (by unfold C₁ C₂ C₃; ring)

theorem finiteChordLevel_varianceBound_of_pointwise {d : ℕ} (hd : 0 < d) {m V L E sign : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (hV : 0 < V) (hL : 0 < L) (A B : Bool → ℝ)
    (hBound : let δ := chordLevelDeficit d m (V/(d : ℝ)) L
      let p : CurveParameters := (m,δ,V)
      ∀ (pos : Bool) (a : ℝ), 0 < a →
        let s := if pos then a else -a
        0 ≤ sign*((curveJ m δ s-1/2)/s-E)+curveAffineCorrection d p (A pos) (B pos) s) :
    0 ≤ sign*(V*levelDifferential d L m V (0,1)-E) := by
  apply finiteChordLevel_varianceBound_of_halfLine hd hm hV hL
  intro δ pos σ
  let p : CurveParameters := (m,δ,V)
  let T (a : ℝ) := curveWeight d m δ V (σ*a)
  let J (a : ℝ) := σ*(curveJ m δ (σ*a)-1/2)
  let C (a : ℝ) := a*curveAffineCorrection d p (A pos) (B pos) (σ*a)
  have hσ : |σ| = 1 := by cases pos <;> norm_num [σ]
  have harg (a : ℝ) : σ*a = if pos then a else -a := by cases pos <;> simp [σ]
  have hv : 0 < V/(d : ℝ) := div_pos hV (Nat.cast_pos.mpr hd)
  have hp : p ∈ curveParameterDomain d := ⟨hm,(chordLevelDeficit_spec hd hm hv hL).1,hV⟩
  have hI₀ := integrableOn_curveWeight_power hd hp hσ 0
  have hI₁ : IntegrableOn (fun a => a*T a) (Ioi 0) := by
    simpa only [pow_one] using integrableOn_curveWeight_power hd hp hσ 1
  have hJ : IntegrableOn (fun a => T a*J a) (Ioi 0) := by
    let K := 1+|δ|
    have hMaj : IntegrableOn (fun a => (3/2)*T a+K*(a*T a)) (Ioi 0) := by
      simp only [pow_zero,one_mul] at hI₀
      exact (hI₀.const_mul _).add (hI₁.const_mul K)
    apply hMaj.mono'
    · have hT : Continuous T := (continuous_curveWeight_arg d m δ hV.le).comp
        (continuous_const.mul continuous_id)
      have hZ : Measurable (curveJ m δ) := by
        have hR := measurable_kernelRatio m
        unfold curveJ
        fun_prop
      exact (by unfold J; fun_prop : Measurable (fun a => T a*J a)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with a ha
      have ha' := mem_Ioi.mp ha
      have hJ₀ := curveJ_abs_le_linear pos (δ := δ) hm ha'
      rw [← harg] at hJ₀
      have hT₀ : 0 ≤ T a := (curveWeight_pos d m δ (σ*a) hV.le).le
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hT₀]
      have hJ₁ : |J a| ≤ 3/2+K*a := by
        unfold J
        rw [abs_mul,hσ,one_mul]
        have h := abs_sub (curveJ m δ (σ*a)) (1/2 : ℝ)
        norm_num at h
        dsimp [K]
        linarith only [h,hJ₀]
      exact (mul_le_mul_of_nonneg_left hJ₁ hT₀).trans_eq (by ring)
  have hCorrection (a : ℝ) : T a*C a = a*T a*curveAffineCorrection d p (A pos) (B pos) (σ*a) := by
    unfold C
    ring
  have hC : IntegrableOn (fun a => T a*C a) (Ioi 0) := by
    simp_rw [hCorrection]
    exact curveWeightedAffineCorrection_integrable hd hp pos (A pos) (B pos)
  have hC₀ : ∫ a in Ioi 0, T a*C a = 0 := by
    simp_rw [hCorrection]
    exact curveAffineCorrection_integral_eq_zero hd hp pos (A pos) (B pos)
  apply integral_halfLine_bound_with_correction hI₁ hJ hC hC₀ (fun a _ =>
    (curveWeight_pos d m δ (σ*a) hV.le).le)
  intro a ha
  have ha' := mem_Ioi.mp ha
  have h := hBound pos a ha'
  rw [← harg] at h
  have he : a*((curveJ m δ (σ*a)-1/2)/(σ*a)) = J a := by
    unfold J
    cases pos <;> simp only [σ,Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul] <;>
      field_simp [ha'.ne']
  have hval := mul_nonneg ha'.le h
  calc
    0 ≤ a*(sign*((curveJ m δ (σ*a)-1/2)/(σ*a)-E)+
      curveAffineCorrection d p (A pos) (B pos) (σ*a)) := hval
    _ = sign*(J a-a*E)+C a := by unfold C; rw [mul_add,mul_left_comm a sign,mul_sub,he]

end Chord.AnalyticKernel
