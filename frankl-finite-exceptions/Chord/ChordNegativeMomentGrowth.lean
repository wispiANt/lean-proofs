module

public import Chord.ChordNegativeJGrowth
public import Chord.ChordDensityCovariance
public import Chord.ChordCurveMoments

@[expose] public section

/-! Polynomial bounds in the negative-half coordinate are closed
under the arithmetic of the curvature correction terms. -/

open Set MeasureTheory Filter

namespace Chord.AnalyticKernel

def NegativeMomentGrowth (F : ℝ → ℝ) : Prop :=
  Measurable F ∧ ∃ C : ℝ, ∃ n : ℕ, 0 ≤ C ∧ ∀ a > 0, |F a| ≤ C*(1+a)^n

namespace NegativeMomentGrowth

theorem constant (r : ℝ) : NegativeMomentGrowth (fun _ => r) :=
  ⟨measurable_const,|r|,0,abs_nonneg r,fun _ _ => by simp⟩

theorem coordinate : NegativeMomentGrowth (fun a => a) :=
  ⟨measurable_id,1,1,zero_le_one,fun a ha => by simp [abs_of_pos ha]⟩

theorem mono {F G : ℝ → ℝ} (h : NegativeMomentGrowth F) (hG : Measurable G)
    (habs : ∀ a > 0, |G a| ≤ |F a|) : NegativeMomentGrowth G := by
  obtain ⟨_,C,n,hC,hF⟩ := h
  exact ⟨hG,C,n,hC,fun a ha => (habs a ha).trans (hF a ha)⟩

theorem add {F G : ℝ → ℝ} (hf : NegativeMomentGrowth F) (hg : NegativeMomentGrowth G) :
    NegativeMomentGrowth (fun a => F a+G a) := by
  obtain ⟨hFm,C,n,hC,hF⟩ := hf
  obtain ⟨hGm,D,k,hD,hG⟩ := hg
  refine ⟨hFm.add hGm,C+D,max n k,add_nonneg hC hD,?_⟩
  intro a ha
  have hA : 1 ≤ 1+a := le_add_of_nonneg_right ha.le
  have h₁ := (hF a ha).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (le_max_left n k)) hC)
  have h₂ := (hG a ha).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (le_max_right n k)) hD)
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by rw [add_mul]))

theorem neg {F : ℝ → ℝ} (hf : NegativeMomentGrowth F) :
    NegativeMomentGrowth (fun a => -F a) :=
  hf.mono hf.1.neg (fun _ _ => by rw [abs_neg])

theorem sub {F G : ℝ → ℝ} (hf : NegativeMomentGrowth F) (hg : NegativeMomentGrowth G) :
    NegativeMomentGrowth (fun a => F a-G a) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem mul {F G : ℝ → ℝ} (hf : NegativeMomentGrowth F) (hg : NegativeMomentGrowth G) :
    NegativeMomentGrowth (fun a => F a*G a) := by
  obtain ⟨hFm,C,n,hC,hF⟩ := hf
  obtain ⟨hGm,D,k,hD,hG⟩ := hg
  refine ⟨hFm.mul hGm,C*D,n+k,mul_nonneg hC hD,?_⟩
  intro a ha
  rw [abs_mul,pow_add]
  exact (mul_le_mul (hF a ha) (hG a ha) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem integrableOn_weight {d : ℕ} (hd : 0 < d) {p : CurveParameters}
    (hp : p ∈ curveParameterDomain d) {F : ℝ → ℝ} (h : NegativeMomentGrowth F) :
    IntegrableOn (fun a => curveWeight d p.1 p.2.1 p.2.2 (-a)*F a) (Ioi 0) := by
  obtain ⟨hMeas,C,n,hC,hF⟩ := h
  let T (a : ℝ) := curveWeight d p.1 p.2.1 p.2.2 (-a)
  have hT : Continuous T :=
    (continuous_curveWeight_arg d p.1 p.2.1 hp.2.2.le).comp continuous_neg
  have hI (k : ℕ) : IntegrableOn (fun a => a^k*T a) (Ioi 0) := by
    simpa only [neg_one_mul] using integrableOn_curveWeight_power hd hp (σ := -1) (by norm_num) k
  have h0 : IntegrableOn T (Ioi 0) := by simpa only [pow_zero,one_mul] using hI 0
  apply (((h0.add (hI n)).const_mul (C*2^n))).mono' (hT.measurable.mul hMeas).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with a ha
  have ha' := mem_Ioi.mp ha
  have hTa : 0 ≤ T a := (curveWeight_pos d p.1 p.2.1 (-a) hp.2.2.le).le
  change ‖T a*F a‖ ≤ (C*2^n)*(T a+a^n*T a)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hTa]
  have he := (hF a ha').trans (mul_le_mul_of_nonneg_left (one_add_pow_le_growthEnvelope a ha'.le n) hC)
  exact (mul_le_mul_of_nonneg_left he hTa).trans_eq (by ring)

end NegativeMomentGrowth

end Chord.AnalyticKernel
