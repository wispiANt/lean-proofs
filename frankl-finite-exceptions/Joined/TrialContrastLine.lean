module

public import Joined.TrialAllowedSecond
public import Joined.TrialLineRegular

@[expose] public section

open MeasureTheory
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_contrast_line (F : ℝ → ℝ → ℝ) (v : ℝ≥0) (M c : ℝ)
    (hF : AllowedWeight F v M c) (P : ℝ) (hP : 1 ≤ P) (w : ℝ) :
    let f (x : ℝ) := P * (F x w - F x (w-1/P))
    (∀ x, HasDerivAt f (deriv f x) x) ∧ (∀ x, |deriv f x| ≤ M) ∧
      LipschitzWith M.toNNReal (deriv f) := by
  intro f
  let D (p : ℝ × ℝ) : ℂ := (P * (F p.1 p.2 - F p.1 (p.2-1/P)) : ℝ)
  obtain ⟨hM,hD,_,hB,_⟩ := trial_allowed_second F v M c hF P hP
  let u : ℝ × ℝ := (1,0)
  let p : ℝ × ℝ := (0,w)
  have hu : ‖u‖ ≤ 1 := by simp [u,Prod.norm_def]
  have e (t : ℝ) : p + t • u = (t,w) := by ext <;> simp [p,u]
  obtain ⟨h₁,h₂⟩ := trial_line_regular (D := D) hD M.toNNReal
    (fun x => by rw [Real.coe_toNNReal _ hM]; exact hB x) p u hu
  have ef : (fun t : ℝ => (D (p+t • u)).re) = f := by
    funext t
    rw [e]
    rfl
  rw [ef] at h₁
  have ed : deriv f = fun t => (fderiv ℝ D (p+t • u) u).re := funext fun t => (h₁ t).deriv
  rw [ed]
  refine ⟨h₁,fun t => ?_,h₂⟩
  refine (Complex.abs_re_le_norm _).trans (((fderiv ℝ D (p+t • u)).le_opNorm u).trans ?_)
  refine (mul_le_of_le_one_right (norm_nonneg _) hu).trans ?_
  rw [← norm_iteratedFDeriv_one]
  let g (p : ℝ × ℝ) := deriv (F p.1) p.2
  let G (p : ℝ × ℝ) : ℂ := (g p : ℂ)
  rcases hF with ⟨hc,hFd,_,_,hgc,hgj,hgt⟩
  have hG : ContDiff ℝ 8 G := Complex.ofRealCLM.contDiff.comp hgc
  have hGB (i : ℕ) (hi : i ≤ 8) (p : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ i G p‖ ≤ M*Real.exp (-c*p.1^2) := by
    change ‖iteratedFDeriv ℝ i (Complex.ofRealLI ∘ g) p‖ ≤ _
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hgc.of_le (by exact_mod_cast hi)).contDiffAt le_rfl]
    simpa only [neg_mul] using hgj i hi p.1 p.2
  have hP₀ : 0 < P := by linarith
  let d := 1/P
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

  have ha := trial_average_spatial_jets G 7 hG d M c hc.le hGB
  rw [← hEq] at ha
  refine (ha.2.1 1 (by decide) _).trans (mul_le_of_le_one_right hM ?_)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))

end Window.Pairs
