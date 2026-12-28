module

public import Chord.ChordLevelVarianceSlope

@[expose] public section

/-! Linearity of signed moments on the two half-lines. -/

open Set MeasureTheory Filter

namespace Chord.AnalyticKernel

def CurveMomentIntegrable (d : ℕ) (p : CurveParameters) (f : ℝ → ℝ) : Prop :=
  ∀ pos : Bool,
    let σ : ℝ := if pos then 1 else -1
    IntegrableOn (fun a => curveWeight d p.1 p.2.1 p.2.2 (σ*a)*f (σ*a)) (Ioi 0)

theorem curveMomentIntegrable_tau_monomial {d : ℕ} (hd : 0 < d) {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) (k l : ℕ) :
    CurveMomentIntegrable d p (fun s => s^k*(curveTau d p.1 p.2.2 s)^l) := by
  intro pos σ
  let V := p.2.2
  let m := p.1
  let δ := p.2.1
  let T := curveWeight d m δ V
  let τ := curveTau d m V
  let C := (d : ℝ)/V
  have hV : 0 < V := hp.2.2
  have hC : 0 ≤ C := by unfold C; positivity
  have hσ : |σ| = 1 := by cases pos <;> norm_num [σ]
  have hτ (s : ℝ) : 0 ≤ τ s ∧ τ s ≤ C := by
    have hD := curveDenominator_pos d m s hV.le
    have hg := g_nonneg m s
    unfold τ curveTau
    refine ⟨div_nonneg hg hD.le,(div_le_iff₀ hD).mpr ?_⟩
    have hd₀ : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    unfold C curveDenominator
    have hEq : ((d : ℝ)/V)*(1+V/(d : ℝ)*g m s) = (d : ℝ)/V+g m s := by
      field_simp [hV.ne',hd₀.ne'] <;> ring
    rw [hEq]
    linarith only [hC]
  have hg : Continuous (g m) := continuous_iff_continuousAt.mpr fun s => (hasDerivAt_g m s).continuousAt
  have hD : Continuous (curveDenominator d m V) := by unfold curveDenominator; fun_prop
  have hτc : Continuous τ := hg.div hD (fun s => (curveDenominator_pos d m s hV.le).ne')
  have hT : Continuous T := continuous_curveWeight_arg d m δ hV.le
  have hc : Continuous (fun a : ℝ => T (σ*a)*((σ*a)^k*(τ (σ*a))^l)) := by fun_prop
  have hI := (integrableOn_curveWeight_power hd hp hσ k).const_mul (C^l)
  apply hI.mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi 0) measurableSet_Ioi] with a ha
  have hP : 0 ≤ T (σ*a) := (curveWeight_pos d m δ (σ*a) hV.le).le
  have hAbs : |σ*a| = a := by rw [abs_mul,hσ,one_mul,abs_of_nonneg ha.le]
  have hτ' := hτ (σ*a)
  change ‖T (σ*a)*((σ*a)^k*(τ (σ*a))^l)‖ ≤ C^l*(a^k*T (σ*a))
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hP,abs_mul,abs_pow,abs_pow,hAbs,abs_of_nonneg hτ'.1]
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ'.1 hτ'.2 l)
    (pow_nonneg ha.le k)
  exact (mul_le_mul_of_nonneg_left h hP).trans_eq (by ring)

theorem CurveMomentIntegrable.smul {d : ℕ} {p : CurveParameters} {f : ℝ → ℝ}
    (hf : CurveMomentIntegrable d p f) (c : ℝ) :
    CurveMomentIntegrable d p (fun s => c*f s) := by
  intro pos σ
  have h := (hf pos).const_mul c
  exact h.congr (Eventually.of_forall (fun a => by
    change c*(curveWeight d p.1 p.2.1 p.2.2 (σ*a)*f (σ*a)) =
      curveWeight d p.1 p.2.1 p.2.2 (σ*a)*(c*f (σ*a))
    ring))

theorem CurveMomentIntegrable.add {d : ℕ} {p : CurveParameters} {f g : ℝ → ℝ}
    (hf : CurveMomentIntegrable d p f) (hg : CurveMomentIntegrable d p g) :
    CurveMomentIntegrable d p (fun s => f s+g s) := by
  intro pos σ
  have h := (hf pos).add (hg pos)
  exact h.congr (Eventually.of_forall (fun a => by
    change curveWeight d p.1 p.2.1 p.2.2 (σ*a)*f (σ*a)+
      curveWeight d p.1 p.2.1 p.2.2 (σ*a)*g (σ*a) =
        curveWeight d p.1 p.2.1 p.2.2 (σ*a)*(f (σ*a)+g (σ*a))
    rw [mul_add]))

theorem curveSignedIntegral_add {d : ℕ} {p : CurveParameters} {f g : ℝ → ℝ} (L : ℝ)
    (hf : CurveMomentIntegrable d p f) (hg : CurveMomentIntegrable d p g) :
    curveSignedIntegral d p L (fun s => f s+g s) =
      curveSignedIntegral d p L f+curveSignedIntegral d p L g := by
  have hp₀ := hf true
  have hp₁ := hg true
  have hn₀ := hf false
  have hn₁ := hg false
  simp only [ite_true,one_mul] at hp₀ hp₁
  simp only [Bool.false_eq_true,ite_false,neg_one_mul] at hn₀ hn₁
  unfold curveSignedIntegral
  simp_rw [mul_add]
  rw [integral_add hp₀ hp₁,integral_add hn₀ hn₁]
  ring

theorem curveSignedIntegral_smul (d : ℕ) (p : CurveParameters) (f : ℝ → ℝ) (L c : ℝ) :
    curveSignedIntegral d p L (fun s => c*f s) = c*curveSignedIntegral d p L f := by
  unfold curveSignedIntegral
  have h (a : ℝ) : curveWeight d p.1 p.2.1 p.2.2 a*(c*f a) =
      c*(curveWeight d p.1 p.2.1 p.2.2 a*f a) := by ring
  simp_rw [h,integral_const_mul]
  ring

end Chord.AnalyticKernel
