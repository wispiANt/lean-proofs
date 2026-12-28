module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Joined.PlaneFourier
public import Joined.TrialFourierInputs

@[expose] public section

open MeasureTheory Finset
open scoped FourierTransform

namespace Window.Pairs
noncomputable section

set_option maxHeartbeats 1000000 in
/-- The Fourier representation of the trial average in §32.4, in
contrast and sum coordinates. The inverse transform on the contrast
line and the inverse transform of a density on the plane have finite
second absolute moments. The consecutive difference has only a plane
density, with a second absolute moment proportional to its grid step. -/
theorem trial_fourier_average_representation (G : ℝ × ℝ → ℂ)
    (hG : ContDiff ℝ 7 G) (C c d : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (hd : 0 ≤ d) (hd₁ : d ≤ 1)
    (hB : ∀ i ≤ 7, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i G p‖ ≤ C * Real.exp (-c*p.1^2))
    (hT : ∀ t w, 2 ≤ |w| → G (t,w) = G (t,2)) :
    let V := WithLp 2 (ℝ × ℝ)
    let D (p : ℝ × ℝ) := ∫ s in Set.Ioc (0 : ℝ) 1, G (p-s • ((0 : ℝ),d))
    let L := (8 * (1 + 2 ^ (6 : ℕ))) * Real.sqrt (Real.pi/c) *
      (7*(∫ ξ : ℝ, ((1+‖ξ‖^2)^(2 : ℕ))⁻¹) +
        196*(∫ ξ : V, ((1+‖ξ‖^2)^(2 : ℕ))⁻¹))
    ∃ (line : ℝ → ℂ) (plane diff : V → ℂ),
      0 ≤ L ∧
      Integrable (fun ξ => (1+‖ξ‖^2) * ‖line ξ‖) ∧
      Integrable (fun ξ => (1+‖ξ‖^2) * ‖plane ξ‖) ∧
      Integrable (fun ξ => (1+‖ξ‖^2) * ‖diff ξ‖) ∧
      (∫ ξ, (1+‖ξ‖^2)*‖line ξ‖) + (∫ ξ, (1+‖ξ‖^2)*‖plane ξ‖) ≤ L*C ∧
      (∫ ξ, (1+‖ξ‖^2)*‖diff ξ‖) ≤ L*C*d ∧
      ∀ p : ℝ × ℝ,
        D p = 𝓕⁻ line p.1 + 𝓕⁻ plane (WithLp.toLp 2 p) ∧
        D p - D (p-(0,d)) = 𝓕⁻ diff (WithLp.toLp 2 p) := by
  intro V D L
  let T (t : ℝ) := G (t,2)
  let A (p : ℝ × ℝ) := ∫ s in Set.Ioc (0 : ℝ) 1,
    (G (p-s • ((0 : ℝ),d)) - T p.1)
  let B (p : ℝ × ℝ) := A p - A (p-(0,d))
  obtain ⟨hTc,_,hTb,_,_⟩ := tail_profile_jets G 7 hG C c hB hT
  obtain ⟨hAc,hBc,hAi,hBi⟩ := trial_fourier_spatial_inputs G 6 hG C c d hc hd hd₁ hB hT
  have hfT (i : ℕ) (hi : i ≤ 6) : Integrable (iteratedFDeriv ℝ i T) := by
    exact ((integrable_exp_neg_mul_sq hc).const_mul C).mono'
      (hTc.continuous_iteratedFDeriv (by exact_mod_cast (show i ≤ 7 by omega))).aestronglyMeasurable
      (Filter.Eventually.of_forall (hTb i (by omega)))
  have hJ (i : ℕ) (hi : i ≤ 6) :
      (∫ t, ‖iteratedFDeriv ℝ i T t‖) ≤ C * Real.sqrt (Real.pi/c) := by
    rw [← integral_gaussian, ← integral_const_mul]
    exact integral_mono (hfT i hi).norm ((integrable_exp_neg_mul_sq hc).const_mul C)
      (hTb i (by omega))
  let CT := 7*C*Real.sqrt (Real.pi/c)
  let CA := 84*C*Real.sqrt (Real.pi/c)
  let CB := 112*C*d*Real.sqrt (Real.pi/c)
  have hTJ : (∑ i ∈ range 7, ∫ t, ‖iteratedFDeriv ℝ i T t‖) ≤ CT := by
    have hh : (∑ i ∈ range 7, ∫ t, ‖iteratedFDeriv ℝ i T t‖) ≤
        ∑ _i ∈ range 7, C*Real.sqrt (Real.pi/c) :=
      Finset.sum_le_sum (fun i hi => hJ i (Nat.le_of_lt_succ (mem_range.mp hi)))
    refine hh.trans_eq ?_
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat, CT]
    ring
  have hAJ : (∑ i ∈ range 7, ∫ p, ‖iteratedFDeriv ℝ i A p‖ ∂(volume.prod volume)) ≤ CA := by
    have hh : (∑ i ∈ range 7, ∫ p, ‖iteratedFDeriv ℝ i A p‖ ∂(volume.prod volume)) ≤
        ∑ _i ∈ range 7, 12*C*Real.sqrt (Real.pi/c) :=
      Finset.sum_le_sum (fun i hi => (hAi i (by have := mem_range.mp hi; omega)).2)
    refine hh.trans_eq ?_
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat, CA]
    ring
  have hBJ : (∑ i ∈ range 7, ∫ p, ‖iteratedFDeriv ℝ i B p‖ ∂(volume.prod volume)) ≤ CB := by
    have hh : (∑ i ∈ range 7, ∫ p, ‖iteratedFDeriv ℝ i B p‖ ∂(volume.prod volume)) ≤
        ∑ _i ∈ range 7, 16*C*d*Real.sqrt (Real.pi/c) :=
      Finset.sum_le_sum (fun i hi => (hBi i (by have := mem_range.mp hi; omega)).2)
    refine hh.trans_eq ?_
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat, CB]
    ring
  obtain ⟨hTi,hTm,hTf⟩ := fourier_second_moment (V := ℝ) (by simp) T
    (hTc.of_le (by norm_num)) hfT CT (by dsimp [CT]; positivity) hTJ
  obtain ⟨hApi,hApm,hApf⟩ := plane_fourier_second_moment A (hAc.of_le (by norm_num))
    CA (by dsimp [CA]; positivity) (fun i hi => (hAi i (by omega)).1) hAJ
  obtain ⟨hBpi,hBpm,hBpf⟩ := plane_fourier_second_moment B (hBc.of_le (by norm_num))
    CB (by dsimp [CB]; positivity) (fun i hi => (hBi i (by omega)).1) hBJ
  let J₁ := ∫ ξ : ℝ, ((1 + ‖ξ‖ ^ 2) ^ (2 : ℕ))⁻¹
  let J₂ := ∫ ξ : V, ((1 + ‖ξ‖ ^ 2) ^ (2 : ℕ))⁻¹
  let A₀ : ℝ := 8 * (1 + 2 ^ (6 : ℕ))
  let J := A₀ * Real.sqrt (Real.pi/c) * (7*J₁ + 196*J₂)
  have hJ₁ : 0 ≤ J₁ := integral_nonneg fun _ => by positivity
  have hJ₂ : 0 ≤ J₂ := integral_nonneg fun _ => by positivity
  refine ⟨𝓕 T, 𝓕 (fun p : V => A (WithLp.ofLp p)), 𝓕 (fun p : V => B (WithLp.ofLp p)),
    by dsimp [L]; positivity, hTi,hApi,hBpi,?_,?_,?_⟩
  · change _ ≤ J*C
    refine (add_le_add hTm hApm).trans ?_
    dsimp only [J, CT, CA]
    nlinarith only [mul_nonneg (by dsimp [A₀]; positivity : 0 ≤ A₀*Real.sqrt (Real.pi/c)*C)
      (show 0 ≤ 112*J₂ by positivity)]
  · change _ ≤ J*C*d
    refine hBpm.trans ?_
    dsimp only [J, CB]
    nlinarith only [mul_nonneg (by dsimp [A₀]; positivity : 0 ≤ A₀*Real.sqrt (Real.pi/c)*C*d)
      (show 0 ≤ 7*J₁+84*J₂ by positivity)]
  · have hsplit (p : ℝ × ℝ) : D p = T p.1 + A p := by
      have hcont : Continuous (fun s : ℝ => G (p-s • ((0 : ℝ),d))) := by
        have := hG.continuous
        fun_prop
      have hInt : IntegrableOn (fun s : ℝ => G (p-s • ((0 : ℝ),d))) (Set.Ioc 0 1) :=
        (hcont.intervalIntegrable 0 1).1
      have hconst : IntegrableOn (fun _ : ℝ => T p.1) (Set.Ioc 0 1) := integrableOn_const (by simp)
      simp only [D,A,integral_sub hInt hconst, setIntegral_const, measureReal_def,
        Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
      abel
    intro p
    rw [hTf, hApf, hBpf]
    exact ⟨hsplit p, by rw [hsplit p, hsplit (p-(0,d))]; simp [B]⟩

end
end Window.Pairs
