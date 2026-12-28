module

public import Joined.SparseHazard

@[expose] public section

/-! Lattice normalization of the local hypergeometric profile (§3.1). -/

open Set MeasureTheory

noncomputable section

namespace Diffuse

private theorem gaussian_tail_at_zero :
    splitGaussianTail 0 = Real.sqrt (2*Real.pi) / 2 := by
  have h := integral_gaussian_Ioi (1/2 : ℝ)
  unfold splitGaussianTail
  have he (x : ℝ) : splitGaussianKernel x = Real.exp (-(1/2)*x^2) := by
    rw [splitGaussianKernel]
    congr 1
    ring
  simp_rw [he]
  convert h using 1
  congr 2
  ring

private theorem gaussian_tail_zero_compare (a : ℝ) (ha : 0 ≤ a) :
    0 ≤ splitGaussianTail 0 - splitGaussianTail a ∧
      splitGaussianTail 0 - splitGaussianTail a ≤ a := by
  have hI : Integrable splitGaussianKernel := by
    convert (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1/2)) using 1
    ext x
    unfold splitGaussianKernel
    congr 1
    ring
  rw [splitGaussianTail, splitGaussianTail,
    intervalIntegral.integral_Ioi_sub_Ioi hI.integrableOn ha,
    intervalIntegral.integral_of_le ha]
  refine ⟨integral_nonneg (fun _ => Real.exp_nonneg _), ?_⟩
  have h := setIntegral_mono_on (s := Ioc (0 : ℝ) a) hI.integrableOn (integrableOn_const measure_Ioc_lt_top.ne)
    measurableSet_Ioc (fun x _ => (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  refine h.trans_eq ?_
  simp [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal ha]

/-- The two lattice halves with offsets at most one mesh have total
mass within order mesh of the whole Gaussian integral. -/
theorem splitGaussian_two_halves (a b δ : ℝ) (hδ : 0 < δ)
    (ha : 0 ≤ a ∧ a ≤ δ) (hb : 0 ≤ b ∧ b ≤ δ) (hδ₁ : δ ≤ 1) :
    let G := δ * (∑' n : ℕ, splitGaussianKernel (a+δ*n)) +
      δ * (∑' n : ℕ, splitGaussianKernel (b+δ*n))
    |G - Real.sqrt (2*Real.pi)| ≤
      2*δ + 2*Real.exp (3/2)*δ*Real.sqrt (2*Real.pi) := by
  intro G
  have hhalf (u : ℝ) (hu : 0 ≤ u ∧ u ≤ δ) :
      -(δ) ≤ δ * (∑' n : ℕ, splitGaussianKernel (u+δ*n)) - splitGaussianTail 0 ∧
        δ * (∑' n : ℕ, splitGaussianKernel (u+δ*n)) - splitGaussianTail 0 ≤
          2*Real.exp (3/2)*δ*splitGaussianTail 0 := by
    obtain ⟨hl,hr⟩ := splitGaussian_lattice_tail u δ hu.1 hδ
    change splitGaussianTail u ≤ _ at hl
    change _ ≤ (1 + Real.exp (3/2)*δ*(1+u))*splitGaussianTail u at hr
    have hnear := gaussian_tail_zero_compare u hu.1
    have hp : 0 ≤ splitGaussianTail 0 := integral_nonneg (fun _ => Real.exp_nonneg _)
    have hu₀ := hu.1
    have hε : 0 ≤ 1+Real.exp (3/2)*δ*(1+u) := by positivity
    have hm := mul_le_mul_of_nonneg_left (show splitGaussianTail u ≤ splitGaussianTail 0 by linarith [hnear.1]) hε
    have he := mul_le_mul_of_nonneg_left (show 1+u ≤ 2 by linarith [hu.2])
      (show 0 ≤ Real.exp (3/2)*δ*splitGaussianTail 0 by positivity)
    exact ⟨by linarith [hnear.2,hu.2], by nlinarith⟩
  obtain ⟨ha₀,ha₁⟩ := hhalf a ha
  obtain ⟨hb₀,hb₁⟩ := hhalf b hb
  rw [gaussian_tail_at_zero] at ha₀ ha₁ hb₀ hb₁
  have hpos : 0 ≤ 2*Real.exp (3/2)*δ*Real.sqrt (2*Real.pi) := by positivity
  dsimp [G]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Recover the amplitude of a normalized atom profile once the core
sum has been compared to the full Gaussian integral. -/
theorem split_profile_amplitude (p Z m ε outer : ℝ) (hp : 0 ≤ p) (hZ : 0 < Z)
    (hε : 0 ≤ ε ∧ ε ≤ 1/2) (hout : 0 ≤ outer)
    (hm : |m-Z| ≤ ε*Z)
    (hprob : 1-outer ≤ p*m ∧ p*m ≤ 1) :
    |p*Z-1| ≤ 2*ε+outer := by
  have hlo : Z/2 ≤ m := by
    have h := mul_le_mul_of_nonneg_right hε.2 hZ.le
    nlinarith [(abs_le.mp hm).1]
  have hpZ : p*Z ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left hlo hp
    linarith [hprob.2]
  have hpm : |p*m-p*Z| ≤ 2*ε := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hp]
    refine (mul_le_mul_of_nonneg_left hm hp).trans ?_
    rw [← mul_left_comm ε p Z]
    simpa only [mul_comm (ε : ℝ) 2] using mul_le_mul_of_nonneg_left hpZ hε.1
  exact abs_le.mpr ⟨by linarith [hprob.1,(abs_le.mp hpm).2],
    by linarith [hprob.2,(abs_le.mp hpm).1]⟩

end Diffuse
