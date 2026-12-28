module

public import Joined.AllowedTrialFourier
public import Joined.ShiftAverageJets

@[expose] public section

open MeasureTheory
open scoped NNReal ContDiff
namespace Window.Pairs

/-- The averaging identity used in AllowedTrialFourier also supplies
the second spatial derivatives needed by the one-step remainder. -/
theorem trial_allowed_second (F : ℝ → ℝ → ℝ) (v : ℝ≥0) (C c : ℝ)
    (hF : AllowedWeight F v C c) (P : ℝ) (hP : 1 ≤ P) :
    let D (p : ℝ × ℝ) : ℂ := (P * (F p.1 p.2 - F p.1 (p.2-1/P)) : ℝ)
    let B (p : ℝ × ℝ) := D p - D (p-(0,1/P))
    0 ≤ C ∧ ContDiff ℝ 2 D ∧ ContDiff ℝ 2 B ∧
      (∀ p, ‖iteratedFDeriv ℝ 2 D p‖ ≤ C) ∧
      (∀ p, ‖iteratedFDeriv ℝ 2 B p‖ ≤ C/P) := by
  intro D B
  let g (p : ℝ × ℝ) := deriv (F p.1) p.2
  let G (p : ℝ × ℝ) : ℂ := (g p : ℂ)
  rcases hF with ⟨hc,hFd,_,_,hgc,hgj,hgt⟩
  have hG : ContDiff ℝ 8 G := Complex.ofRealCLM.contDiff.comp hgc
  have hGB (i : ℕ) (hi : i ≤ 8) (p : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ i G p‖ ≤ C*Real.exp (-c*p.1^2) := by
    change ‖iteratedFDeriv ℝ i (Complex.ofRealLI ∘ g) p‖ ≤ _
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hgc.of_le (by exact_mod_cast hi)).contDiffAt le_rfl]
    simpa only [neg_mul] using hgj i hi p.1 p.2
  have hGT (t w : ℝ) (hw : 2 ≤ |w|) : G (t,w) = G (t,2) := by
    change (g (t,w) : ℂ) = (g (t,2) : ℂ)
    rw [show g (t,w) = g (t,2) from hgt t w 2 hw (by norm_num)]
  have hC : 0 ≤ C := by
    simpa using (norm_nonneg _).trans (hGB 0 (by omega) (0,0))
  have hP₀ : 0 < P := by linarith
  let d := 1/P
  have hd : 0 ≤ d := div_nonneg (by norm_num) hP₀.le
  have hd₁ : d ≤ 1 := (div_le_one_of_le₀ hP hP₀.le)
  have hEq : D = fun p => ∫ s in Set.Ioc (0 : ℝ) 1, G (p-s • ((0 : ℝ),d)) := by
    funext p
    have hGc : Continuous (fun w => g (p.1,w)) := hgc.continuous.comp (by fun_prop)
    have hD (w : ℝ) : HasDerivAt (F p.1) (g (p.1,w)) w := (hFd p.1).2.differentiableAt.hasDerivAt
    have hh := trial_weight_average (F p.1) (fun w => g (p.1,w)) hD hGc P p.2 hP₀.ne'
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] at hh
    dsimp only [D]
    rw [hh]
    calc
      _ = ∫ s in Set.Ioc (0 : ℝ) 1, (g (p.1,p.2-s/P) : ℂ) :=
        (integral_ofReal (𝕜 := ℂ) (μ := (volume : Measure ℝ).restrict (Set.Ioc 0 1))
          (f := fun s : ℝ => g (p.1,p.2-s/P))).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with s
        have hp : p - s • ((0 : ℝ),d) = (p.1,p.2-s/P) := by ext <;> simp [d,div_eq_mul_inv]
        rw [hp]

  have ha := trial_average_spatial_jets G 7 hG d C c hc.le hGB
  rw [← hEq] at ha
  have hD₂ : ContDiff ℝ 2 D := ha.1.of_le (by norm_num)
  have hB₂ : ContDiff ℝ 2 B := hD₂.sub (hD₂.comp (contDiff_id.sub contDiff_const))
  have hb (p : ℝ × ℝ) : C * Real.exp (-c*p.1^2) ≤ C :=
    mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)))
  refine ⟨hC, hD₂, hB₂, fun p => (ha.2.1 2 (by decide) p).trans (hb p), fun p => ?_⟩
  refine (ha.2.2 2 (by decide) p).trans ?_
  rw [abs_of_nonneg hd, show C/P = C*d by unfold d; ring]
  exact mul_le_mul_of_nonneg_right (hb p) hd

end Window.Pairs
