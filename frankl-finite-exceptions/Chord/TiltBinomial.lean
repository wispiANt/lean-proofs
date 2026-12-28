module

public import Chord.TiltJIntegrable
public import Chord.BinomialStrict
public import Chord.RoundingCutoff
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The tilted success parameter of a Bernoulli trial and its
binomial cutoff derivative. -/

open Filter MeasureTheory Set
open scoped Topology

namespace Chord

noncomputable def tiltBernoulli (m s : ℝ) : ℝ :=
  m*Real.exp s/(1-m+m*Real.exp s)

theorem bernoulli_denominator_pos {m : ℝ} (hm : 0 < m) (hm₁ : m < 1) (s : ℝ) :
    0 < 1-m+m*Real.exp s := add_pos (sub_pos.mpr hm₁) (mul_pos hm (Real.exp_pos _))

theorem one_sub_tiltBernoulli {m : ℝ} (hm : 0 < m) (hm₁ : m < 1) (s : ℝ) :
    1-tiltBernoulli m s = (1-m)/(1-m+m*Real.exp s) := by
  have hx := (bernoulli_denominator_pos hm hm₁ s).ne'
  unfold tiltBernoulli
  field_simp
  ring

theorem hasDerivAt_tiltBernoulli {m : ℝ} (hm : 0 < m) (hm₁ : m < 1) (s : ℝ) :
    HasDerivAt (tiltBernoulli m)
      (m*(1-m)*Real.exp s/(1-m+m*Real.exp s)^2) s := by
  have hN := (Real.hasDerivAt_exp s).const_mul m
  have hD := hN.const_add (1-m)
  have he := hN.div hD (bernoulli_denominator_pos hm hm₁ s).ne'
  convert he using 1
  · rfl
  · change m*(1-m)*Real.exp s/(1-m+m*Real.exp s)^2 =
      (m*Real.exp s*(1-m+m*Real.exp s) - m*Real.exp s*(m*Real.exp s))/(1-m+m*Real.exp s)^2
    congr 1
    ring

theorem bernoulli_kernel_closed_form {m : ℝ} (hm : 0 < m) (hm₁ : m < 1) (s : ℝ) :
    1+m*(1-m)*AnalyticKernel.g m s = Real.exp (-m*s)*(1-m+m*Real.exp s) := by
  rw [AnalyticKernel.g_eq_exp_integrals, AnalyticKernel.exp_integral (sub_pos.mpr hm₁).ne',
    AnalyticKernel.exp_integral (neg_ne_zero.mpr hm.ne'), mul_add, mul_left_comm (Real.exp (-m*s)) m,
    ← Real.exp_add, show -m*s+s = (1-m)*s by ring]
  field_simp
  ring

theorem tiltBernoulli_tendsto_atBot {m : ℝ} (hm₁ : m < 1) :
    Tendsto (tiltBernoulli m) atBot (𝓝 0) := by
  have hN : Tendsto (fun s : ℝ => m*Real.exp s) atBot (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_atBot.const_mul m
  have hD : Tendsto (fun s : ℝ => 1-m+m*Real.exp s) atBot (𝓝 (1-m)) := by
    simpa only [add_zero] using hN.const_add (1-m)
  have h := hN.div hD (sub_pos.mpr hm₁).ne'
  rw [zero_div] at h
  exact h.congr' (Eventually.of_forall fun _ => rfl)

theorem tiltBernoulli_tendsto_atTop {m : ℝ} (hm : 0 < m) (hm₁ : m < 1) :
    Tendsto (tiltBernoulli m) atTop (𝓝 1) := by
  have he (s : ℝ) : tiltBernoulli m s = 1-(1-m)*Real.exp (-s)/(m+(1-m)*Real.exp (-s)) := by
    have hden : 0 < m+(1-m)*Real.exp (-s) := add_pos hm (mul_pos (sub_pos.mpr hm₁) (Real.exp_pos _))
    rw [← sub_sub_self 1 (tiltBernoulli m s), one_sub_tiltBernoulli hm hm₁ s]
    congr 1
    apply (div_eq_div_iff (bernoulli_denominator_pos hm hm₁ s).ne' hden.ne').mpr
    have hprod : Real.exp s*Real.exp (-s) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination -m*(1-m)*hprod
  rw [funext he]
  have h := (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot : Tendsto (fun s : ℝ => -s) atTop atBot)).const_mul (1-m)
  have h' := h.div (h.const_add m) (by simpa using hm.ne')
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h'

theorem binCDF_at_zero {d k : ℕ} : binCDF d k 0 = 1 := by
  unfold binCDF
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [zero_pow hj]
  · simp

theorem binCDF_at_one {d k : ℕ} (hk : k < d) : binCDF d k 1 = 0 := by
  unfold binCDF
  apply Finset.sum_eq_zero
  intro j hj
  have hd : d-j ≠ 0 := by simp only [Finset.mem_range] at hj; omega
  simp [zero_pow hd]

theorem hasDerivAt_binCDF_tiltBernoulli {n k : ℕ} (hk : k ≤ n)
    {m : ℝ} (hm : 0 < m) (hm₁ : m < 1) (s : ℝ) :
    let d := n+1
    let v := m*(1-m)
    let δ := (d : ℝ)*m-k
    HasDerivAt (fun s => binCDF d k (tiltBernoulli m s))
      (-(binomialSlope n k m*((d : ℝ)*v*Real.exp ((1-m-δ)*s)/(1+v*AnalyticKernel.g m s)^(d+1)))) s := by
  let d := n+1
  let v := m*(1-m)
  let δ := (d : ℝ)*m-k
  let B := 1-m+m*Real.exp s
  have hB : 0 < B := bernoulli_denominator_pos hm hm₁ s
  have hpow : B^(d+1) = B^k * B^(n-k) * B^2 := by
    rw [← pow_add, ← pow_add, show k+(n-k)+2 = d+1 by dsimp [d]; omega]
  have he : Real.exp ((1-m-δ)*s) = (Real.exp (-m*s))^(d+1)*(Real.exp s)^k*Real.exp s := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [δ, d]
    push_cast
    ring
  have hd := (binCDF_hasDerivAt hk (tiltBernoulli m s)).comp s (hasDerivAt_tiltBernoulli hm hm₁ s)
  convert hd using 1
  · rfl
  · change -(binomialSlope n k m*((d : ℝ)*v*Real.exp ((1-m-δ)*s)/(1+v*AnalyticKernel.g m s)^(d+1))) =
      -(d : ℝ)*binomialSlope n k (tiltBernoulli m s)*(v*Real.exp s/B^2)
    have hden : tiltBernoulli m s = m*Real.exp s/B := rfl
    have hcomp : 1-tiltBernoulli m s = (1-m)/B := one_sub_tiltBernoulli hm hm₁ s
    rw [show 1+v*AnalyticKernel.g m s = Real.exp (-m*s)*B from bernoulli_kernel_closed_form hm hm₁ s,
      he, mul_pow, hpow, binomialSlope, binomialSlope, hcomp, hden, div_pow, div_pow, mul_pow]
    field_simp

theorem binCDF_eq_tilt_J {n k : ℕ} (hk : k ≤ n) {m : ℝ} (hm : 0 < m) (hm₁ : m < 1) :
    let d := n+1
    let v := m*(1-m)
    let δ := (d : ℝ)*m-k
    let J (s : ℝ) := (d : ℝ)*v*Real.exp ((1-m-δ)*s)/(1+v*AnalyticKernel.g m s)^(d+1)
    binCDF d k m / binomialSlope n k m = (∫ s in Ioi 0, J s) ∧
      (1-binCDF d k m) / binomialSlope n k m = (∫ s in Ioi 0, J (-s)) := by
  let d := n+1
  let v := m*(1-m)
  let δ := (d : ℝ)*m-k
  let J (s : ℝ) := (d : ℝ)*v*Real.exp ((1-m-δ)*s)/(1+v*AnalyticKernel.g m s)^(d+1)
  let L := binomialSlope n k m
  let P (s : ℝ) := binCDF d k (tiltBernoulli m s)
  have hv : 0 < v := mul_pos hm (sub_pos.mpr hm₁)
  have hL : 0 < L := mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk)) (pow_pos hm _))
    (pow_pos (sub_pos.mpr hm₁) _)
  have hr (s : ℝ) : 0 < 1+v*AnalyticKernel.g m s := by
    rw [show 1+v*AnalyticKernel.g m s = Real.exp (-m*s)*(1-m+m*Real.exp s) from
      bernoulli_kernel_closed_form hm hm₁ s]
    exact mul_pos (Real.exp_pos _) (bernoulli_denominator_pos hm hm₁ s)
  have hc : Continuous (AnalyticKernel.g m) :=
    continuous_iff_continuousAt.mpr fun s => (AnalyticKernel.hasDerivAt_g m s).continuousAt
  have hJ : Continuous J :=
    (by fun_prop : Continuous (fun s : ℝ => (d : ℝ)*v*Real.exp ((1-m-δ)*s))).div
      (((continuous_const.add (continuous_const.mul hc)).pow _))
      (fun s => pow_ne_zero _ (hr s).ne')
  have hdp (s : ℝ) : HasDerivAt P (-L*J s) s := by
    simpa only [neg_mul] using hasDerivAt_binCDF_tiltBernoulli hk hm hm₁ s
  have hpzero : P 0 = binCDF d k m := by
    have he : tiltBernoulli m 0 = m := by simp [tiltBernoulli]
    simp [P, he]
  have hpTop : Tendsto P atTop (𝓝 0) := by
    have h := (binCDF_hasDerivAt hk 1).continuousAt.tendsto.comp (tiltBernoulli_tendsto_atTop hm hm₁)
    rw [binCDF_at_one (show k < d by dsimp [d]; omega)] at h
    exact h
  have hpBot : Tendsto P atBot (𝓝 1) := by
    have h := (binCDF_hasDerivAt hk 0).continuousAt.tendsto.comp (tiltBernoulli_tendsto_atBot hm₁)
    rw [binCDF_at_zero] at h
    exact h
  have hJpos : IntegrableOn J (Ioi 0) := by
    have hγ : 1-m-δ < ((d+1 : ℕ) : ℝ)*(1-m) := by
      dsimp [δ,d]
      push_cast
      nlinarith only [show (k : ℝ) ≤ n by exact_mod_cast hk]
    have h := integrableOn_halfKernel_power (d := d+1) (sub_nonneg.mpr hm₁.le) hv hγ
    simp only [halfKernel_eq_g_pos] at h
    simpa only [J, IntegrableOn, mul_div_assoc, mul_assoc] using h.const_mul (d : ℝ)
  have hJneg : IntegrableOn (fun s => J (-s)) (Ioi 0) := by
    have hγ : m+δ-1 < ((d+1 : ℕ) : ℝ)*m := by
      dsimp [δ,d]
      push_cast
      nlinarith only [Nat.cast_nonneg (α := ℝ) k]
    have h := integrableOn_halfKernel_power (d := d+1) hm.le hv hγ
    simp only [halfKernel_eq_g_neg] at h
    have he (s : ℝ) : (1-m-δ)*(-s) = (m+δ-1)*s := by ring
    simpa only [J, he, IntegrableOn, mul_div_assoc, mul_assoc] using h.const_mul (d : ℝ)
  constructor
  · have hEq (t : ℝ) : (∫ s in 0..t, J s) = (P 0-P t)/L := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hdp s) ((hJ.const_mul (-L)).intervalIntegrable 0 t)
      rw [intervalIntegral.integral_const_mul] at h
      apply (eq_div_iff hL.ne').mpr
      linarith only [h]
    have htend : Tendsto (fun t => ∫ s in 0..t, J s) atTop (𝓝 (P 0/L)) := by
      simp_rw [hEq]
      simpa using (hpTop.const_sub (P 0)).div_const L
    rw [hpzero] at htend
    exact tendsto_nhds_unique htend (intervalIntegral_tendsto_integral_Ioi 0 hJpos tendsto_id)
  · have hEq (t : ℝ) : (∫ s in 0..t, J (-s)) = (P (-t)-P 0)/L := by
      have hdNeg (s : ℝ) : HasDerivAt (fun s => P (-s)) (L*J (-s)) s := by
        simpa only [Function.comp_def, mul_neg_one, neg_mul, neg_neg] using
          (hdp (-s)).comp s (hasDerivAt_neg s)
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hdNeg s) (((hJ.comp continuous_neg).const_mul L).intervalIntegrable 0 t)
      rw [intervalIntegral.integral_const_mul] at h
      apply (eq_div_iff hL.ne').mpr
      simpa only [neg_zero, mul_comm] using h
    have htend : Tendsto (fun t => ∫ s in 0..t, J (-s)) atTop (𝓝 ((1-P 0)/L)) := by
      simp_rw [hEq]
      exact ((hpBot.comp
        (tendsto_neg_atTop_atBot : Tendsto (fun s : ℝ => -s) atTop atBot)).sub_const (P 0)).div_const L
    rw [hpzero] at htend
    exact tendsto_nhds_unique htend (intervalIntegral_tendsto_integral_Ioi 0 hJneg tendsto_id)

end Chord
