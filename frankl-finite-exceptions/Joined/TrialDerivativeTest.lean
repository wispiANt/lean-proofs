module

public import Joined.DirectionalJets
public import Joined.PairDefinitions
public import Joined.SmoothParts

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_derivative_test (F : ℝ → ℝ → ℝ) (v : ℝ≥0) (M decay : ℝ)
    (hF : AllowedWeight F v M decay) (w : ℝ) :
    let f (x : ℝ) := deriv (F x) w / max 1 M
    SmoothTest f ∧ LipschitzWith 1 f := by
  intro f
  let K := max 1 M
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let G (p : ℝ × ℝ) := deriv (F p.1) p.2
  let u : ℝ × ℝ := (1,0)
  let D (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := fderiv ℝ g p u
  have hu : ‖u‖ = 1 := by simp [u,Prod.norm_def]
  obtain ⟨hc,_,_,_,hg,hb,_⟩ := hF
  have hg₀ : ContDiff ℝ 3 G := hg.of_le (by norm_num)
  have hg₁ : ContDiff ℝ 2 (D G) :=
    (ContinuousLinearMap.apply ℝ ℝ u).contDiff.comp (hg₀.fderiv_right (by norm_num))
  have hg₂ : ContDiff ℝ 1 (D (D G)) :=
    (ContinuousLinearMap.apply ℝ ℝ u).contDiff.comp (hg₁.fderiv_right (by norm_num))
  have step (g : ℝ × ℝ → ℝ) (n : ℕ) (h : ContDiff ℝ (n+1 : ℕ) g) (p : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ n (D g) p‖ ≤ ‖iteratedFDeriv ℝ (n+1) g p‖ := by
    simpa only [hu,one_mul] using directional_jet_bound g n h p u
  have hbound (i : ℕ) (hi : i ≤ 8) (p : ℝ × ℝ) : ‖iteratedFDeriv ℝ i G p‖ ≤ K := by
    have hm : 0 ≤ M := by simpa using (norm_nonneg _).trans (hb 0 (by decide) 0 0)
    exact (hb i hi p.1 p.2).trans ((mul_le_of_le_one_right hm (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hc.le (sq_nonneg _))))).trans (le_max_right _ _))
  let φ (g : ℝ × ℝ → ℝ) (x : ℝ) := g (x,w)/K
  have hd (g : ℝ × ℝ → ℝ) (h : Differentiable ℝ g) (x : ℝ) :
      HasDerivAt (φ g) (φ (D g) x) x := by
    have hline : HasDerivAt (fun t : ℝ => (t,w)) u x :=
      (hasDerivAt_id' x).prodMk (hasDerivAt_const x w)
    exact ((h _).hasFDerivAt.comp_hasDerivAt x hline).div_const K
  have bd (g : ℝ × ℝ → ℝ) (x : ℝ) (h : ‖iteratedFDeriv ℝ 0 g (x,w)‖ ≤ K) :
      |φ g x| ≤ 1 := by
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
    unfold φ
    rw [abs_div,abs_of_pos hk]
    exact (div_le_one hk).mpr h
  have h₀ := hd G (hg₀.differentiable (by norm_num))
  constructor
  · refine ⟨φ (D G),φ (D (D G)),φ (D (D (D G))),fun x =>
      ⟨h₀ x,hd _ (hg₁.differentiable (by norm_num)) x,
        hd _ (hg₂.differentiable (by norm_num)) x,bd _ _ ?_,bd _ _ ?_⟩⟩
    · exact (step _ 0 (hg₁.of_le (by norm_num)) _).trans
        ((step _ 1 (hg₀.of_le (by norm_num)) _).trans (hbound _ (by decide) _))
    · exact (step _ 0 hg₂ _).trans ((step _ 1 hg₁ _).trans
        ((step _ 2 hg₀ _).trans (hbound _ (by decide) _)))
  · apply lipschitzWith_of_nnNorm_deriv_le (𝕜 := ℝ) (f := φ G) (fun x => (h₀ x).differentiableAt)
    intro x
    change ‖deriv (φ G) x‖ ≤ (1 : ℝ)
    rw [(h₀ x).deriv,Real.norm_eq_abs]
    exact bd _ _ ((step _ 0 (hg₀.of_le (by norm_num)) _).trans (hbound _ (by decide) _))

end Window.Pairs
