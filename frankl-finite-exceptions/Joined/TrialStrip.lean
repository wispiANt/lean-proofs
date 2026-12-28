module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Joined.TrialPrimitive

@[expose] public section

open MeasureTheory
open scoped Interval

namespace Window.Pairs
noncomputable section

/-- The trial weight splits into the common tail and a remainder supported
in a strip in the sum coordinate. The remainder retains Gaussian decay
in the contrast coordinate. -/
theorem trial_weight_strip
    (F G : ℝ → ℝ → ℝ) (tail : ℝ → ℝ)
    (hFG : ∀ t w, HasDerivAt (F t) (G t w) w)
    (hG : ∀ t, Continuous (G t))
    (hTail : ∀ t w, 2 ≤ |w| → G t w = tail t)
    (C c : ℝ) (hGbound : ∀ t w, |G t w| ≤ C * Real.exp (-c * t^2))
    (P z x y : ℝ) (hP : 1 ≤ P) :
    let remainder := P * (F (x-y) (z/P-x-y) - F (x-y) ((z-1)/P-x-y)) - tail (x-y)
    |remainder| ≤ 2 * C * Real.exp (-c * (x-y)^2) ∧
      (3 ≤ |z/P-x-y| → remainder = 0) := by
  let t := x-y
  let w := z/P-x-y
  have hp : 0 < P := by linarith
  have hw : (z-1)/P-x-y = w-1/P := by dsimp [w]; ring
  have htail : |tail t| ≤ C * Real.exp (-c * t^2) := by
    rw [← hTail t 2 (by norm_num)]
    exact hGbound t 2
  have hint : IntervalIntegrable (fun s : ℝ => G t (w-s/P)) volume 0 1 := by
    have hg := hG t
    exact (show Continuous (fun s : ℝ => G t (w-s/P)) by fun_prop).intervalIntegrable _ _
  have heq :
      P * (F t w - F t ((z-1)/P-x-y)) - tail t =
        ∫ s in 0..1, G t (w-s/P) - tail t := by
    rw [hw, trial_weight_average (F t) (G t) (hFG t) (hG t) P w hp.ne',
      intervalIntegral.integral_sub hint (intervalIntegrable_const)]
    simp
  change |P * (F t w - F t ((z-1)/P-x-y)) - tail t| ≤ _ ∧
    (3 ≤ |w| → P * (F t w - F t ((z-1)/P-x-y)) - tail t = 0)
  rw [heq]
  constructor
  · rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 2*C*Real.exp (-c*t^2)) ?_).trans_eq (by simp [t])
    intro s hs
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [hGbound t (w-s/P)])
  · intro h
    calc
      _ = ∫ _ : ℝ in 0..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
        have hd : |s/P| ≤ 1 := by
          rw [abs_of_nonneg (div_nonneg hs.1 hp.le), div_le_iff₀ hp]
          linarith [hs.2]
        have htri : |w| ≤ |w-s/P| + |s/P| := by
          simpa [sub_add_cancel] using abs_add_le (w-s/P) (s/P)
        change G t (w-s/P) - tail t = 0
        rw [hTail t _ (by linarith), sub_self]
      _ = 0 := by simp

/-- A Gaussian bound in the contrast coordinate and a fixed width in the
sum coordinate give a uniform spatial L¹ bound before Fourier inversion. -/
theorem trial_strip_integrable
    (f : ℝ × ℝ → ℝ) (hf : Measurable f)
    (c C R center : ℝ) (hc : 0 < c) (hR : 0 ≤ R)
    (hbound : ∀ t w, |f (t,w)| ≤ C * Real.exp (-c*t^2))
    (hsupp : ∀ t w, R < |w-center| → f (t,w) = 0) :
    Integrable f (volume.prod volume) ∧
      (∫ p, |f p| ∂(volume.prod volume)) ≤ C * Real.sqrt (Real.pi/c) * (2*R) := by
  let s := Set.Icc (center-R) (center+R)
  let g (t : ℝ) := C * Real.exp (-c*t^2)
  let q := Set.indicator s (fun _ : ℝ => (1 : ℝ))
  have hs : MeasurableSet s := measurableSet_Icc
  have hi : Integrable g volume := (integrable_exp_neg_mul_sq hc).const_mul C
  have hq : Integrable q volume := (integrableOn_const (C := (1 : ℝ))
    (μ := volume) (s := s) (by simp [s])).integrable_indicator hs
  have hp : Integrable (fun p : ℝ × ℝ => g p.1 * q p.2) (volume.prod volume) :=
    hi.mul_prod hq
  have hh (p : ℝ × ℝ) : ‖f p‖ ≤ g p.1 * q p.2 := by
    rcases p with ⟨t,w⟩
    rw [Real.norm_eq_abs]
    by_cases hw : w ∈ s
    · simpa [q,g,Set.indicator_of_mem hw] using hbound t w
    · have hn : R < |w-center| := lt_of_not_ge (fun h => hw (by
        obtain ⟨h₁,h₂⟩ := abs_le.mp h
        exact ⟨by linarith, by linarith⟩))
      simp [hsupp t w hn, q, Set.indicator_of_notMem hw]
  have hfi : Integrable f (volume.prod volume) :=
    hp.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hh)
  refine ⟨hfi, ?_⟩
  calc
    _ ≤ ∫ p : ℝ × ℝ, g p.1 * q p.2 ∂(volume.prod volume) :=
      integral_mono hfi.abs hp (fun p => by simpa only [Real.norm_eq_abs] using hh p)
    _ = _ := by
      rw [integral_prod_mul]
      have hg' : (∫ t, g t) = C * Real.sqrt (Real.pi/c) := by
        simp only [g, integral_const_mul, integral_gaussian]
      have hq' : (∫ w, q w) = 2*R := by
        rw [integral_indicator hs, setIntegral_const]
        simp [s,hR]
        ring
      rw [hg',hq']

end
end Window.Pairs
