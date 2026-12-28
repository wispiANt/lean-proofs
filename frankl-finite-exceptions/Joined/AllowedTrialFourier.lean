module

public import Mathlib.Analysis.Complex.Basic
public import Joined.PairDefinitions
public import Joined.TrialFourierFirstDerivative
public import Joined.TrialPrimitive

@[expose] public section

open MeasureTheory
open scoped FourierTransform NNReal ContDiff

namespace Window.Pairs
noncomputable section

/-- The Fourier bound of §32.4 in contrast and sum coordinates. Choose
the constant before the grid and offset. The undifferentiated weight
and each first directional derivative admit a line term and a plane
density. The consecutive difference has a plane density alone and
its moment bound includes the factor (1/P). -/
theorem allowed_trial_fourier_uniform (C c : ℝ) :
    ∃ K : ℝ, ∀ (F : ℝ → ℝ → ℝ) (v : ℝ≥0), AllowedWeight F v C c →
      0 ≤ K ∧ ∀ P : ℝ, 1 ≤ P → ∀ u : Option (ℝ × ℝ),
      let V := WithLp 2 (ℝ × ℝ)
      let D (p : ℝ × ℝ) : ℂ := (P * (F p.1 p.2 - F p.1 (p.2-1/P)) : ℝ)
      let A := u.elim D (fun v p => fderiv ℝ D p v)
      let Ddiff (p : ℝ × ℝ) := D p - D (p-(0,1/P))
      let B := u.elim Ddiff (fun v p => fderiv ℝ Ddiff p v)
      let scale := u.elim 1 (fun v => ‖v‖)
      ∃ (line : ℝ → ℂ) (plane diff : V → ℂ),
        Integrable (fun ξ => (1+‖ξ‖^2) * ‖line ξ‖) ∧
        Integrable (fun ξ => (1+‖ξ‖^2) * ‖plane ξ‖) ∧
        Integrable (fun ξ => (1+‖ξ‖^2) * ‖diff ξ‖) ∧
        (∫ ξ, (1+‖ξ‖^2)*‖line ξ‖) + (∫ ξ, (1+‖ξ‖^2)*‖plane ξ‖) ≤ K*scale ∧
        (∫ ξ, (1+‖ξ‖^2)*‖diff ξ‖) ≤ K*scale/P ∧
        ∀ p : ℝ × ℝ, A p = 𝓕⁻ line p.1 + 𝓕⁻ plane (WithLp.toLp 2 p) ∧
          B p = 𝓕⁻ diff (WithLp.toLp 2 p) := by
  let V := WithLp 2 (ℝ × ℝ)
  let L := (8 * (1 + 2 ^ (6 : ℕ))) * Real.sqrt (Real.pi/c) *
    (7*(∫ ξ : ℝ, ((1+‖ξ‖^2)^(2 : ℕ))⁻¹) +
      196*(∫ ξ : V, ((1+‖ξ‖^2)^(2 : ℕ))⁻¹))
  refine ⟨L*C, ?_⟩
  intro F v hF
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
  refine ⟨by dsimp [L]; positivity, ?_⟩
  intro P hP u V' D A Ddiff B scale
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

  cases u with
  | none =>
    obtain ⟨line,plane,diff,_,hl,hp,hdiff,hpbound,hdbound,hrep⟩ :=
      trial_fourier_average_representation G (hG.of_le (by norm_num)) C c d hC hc hd hd₁
        (fun i hi => hGB i (by omega)) hGT
    refine ⟨line,plane,diff,hl,hp,hdiff,?_,?_,?_⟩
    · simpa [scale,L] using hpbound
    · simpa [scale,L,d,div_eq_mul_inv] using hdbound
    · intro p
      simpa [A,B,Ddiff,hEq,d] using hrep p
  | some u =>
    obtain ⟨line,plane,diff,hl,hp,hdiff,hpbound,hdbound,hrep⟩ :=
      trial_fourier_first_derivative G hG C c d hC hc hd hd₁ hGB hGT u
    refine ⟨line,plane,diff,hl,hp,hdiff,?_,?_,?_⟩
    · simpa [scale,L,mul_assoc] using hpbound
    · simpa [scale,L,d,div_eq_mul_inv,mul_assoc] using hdbound
    · intro p
      simpa [A,B,Ddiff,hEq,d] using hrep p

theorem allowed_trial_fourier_bound (F : ℝ → ℝ → ℝ) (v : ℝ≥0) (C c : ℝ)
    (hF : AllowedWeight F v C c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ P : ℝ, 1 ≤ P → ∀ u : Option (ℝ × ℝ),
      let V := WithLp 2 (ℝ × ℝ)
      let D (p : ℝ × ℝ) : ℂ := (P * (F p.1 p.2 - F p.1 (p.2-1/P)) : ℝ)
      let A := u.elim D (fun v p => fderiv ℝ D p v)
      let Ddiff (p : ℝ × ℝ) := D p - D (p-(0,1/P))
      let B := u.elim Ddiff (fun v p => fderiv ℝ Ddiff p v)
      let scale := u.elim 1 (fun v => ‖v‖)
      ∃ (line : ℝ → ℂ) (plane diff : V → ℂ),
        Integrable (fun ξ => (1+‖ξ‖^2) * ‖line ξ‖) ∧
        Integrable (fun ξ => (1+‖ξ‖^2) * ‖plane ξ‖) ∧
        Integrable (fun ξ => (1+‖ξ‖^2) * ‖diff ξ‖) ∧
        (∫ ξ, (1+‖ξ‖^2)*‖line ξ‖) + (∫ ξ, (1+‖ξ‖^2)*‖plane ξ‖) ≤ K*scale ∧
        (∫ ξ, (1+‖ξ‖^2)*‖diff ξ‖) ≤ K*scale/P ∧
        ∀ p : ℝ × ℝ, A p = 𝓕⁻ line p.1 + 𝓕⁻ plane (WithLp.toLp 2 p) ∧
          B p = 𝓕⁻ diff (WithLp.toLp 2 p) := by
  obtain ⟨K,h⟩ := allowed_trial_fourier_uniform C c
  exact ⟨K,h F v hF⟩

end
end Window.Pairs
