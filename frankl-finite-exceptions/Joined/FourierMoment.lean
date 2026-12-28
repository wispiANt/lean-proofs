module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open scoped FourierTransform
namespace Window.Pairs
noncomputable section

/-- The absolutely continuous part of the Fourier estimate in §32.4.
Six integrable derivatives suffice for an inverse-Fourier representation
with an integrable second absolute moment in dimension at most two. -/
theorem fourier_second_moment {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (hdim : Module.finrank ℝ V ≤ 2) (f : V → ℂ) (hf : ContDiff ℝ 6 f)
    (hD : ∀ n : ℕ, n ≤ 6 → Integrable (iteratedFDeriv ℝ n f))
    (C : ℝ) (_hC : 0 ≤ C)
    (hJ : ∑ j ∈ Finset.range 7, ∫ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C) :
    Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) * ‖𝓕 f ξ‖) ∧
    (∫ ξ, (1 + ‖ξ‖ ^ 2) * ‖𝓕 f ξ‖) ≤
      (8 * (1 + 2 ^ (6 : ℕ)) * C) * (∫ ξ : V, ((1 + ‖ξ‖ ^ 2) ^ (2 : ℕ))⁻¹) ∧
    (∀ x, 𝓕⁻ (𝓕 f) x = f x) := by
  have h₀ : Integrable f := by
    refine (hD 0 (by decide)).norm.mono' hf.continuous.aestronglyMeasurable
      (ae_of_all _ fun ξ => ?_)
    rw [norm_iteratedFDeriv_zero]
  have hcF : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ h₀
  have hbound₀ (ξ : V) : ‖𝓕 f ξ‖ ≤ C := by
    refine (Real.norm_fourier_le_integral_norm f ξ).trans ?_
    refine le_trans ?_ hJ
    have h := Finset.single_le_sum
      (f := fun j : ℕ => ∫ x, ‖iteratedFDeriv ℝ j f x‖)
      (fun j _ => integral_nonneg fun x => norm_nonneg _) (Finset.mem_range.mpr (show 0 < 7 by decide))
    simpa only [norm_iteratedFDeriv_zero] using h
  have hbound₆ (ξ : V) : ‖ξ‖ ^ (6 : ℕ) * ‖𝓕 f ξ‖ ≤ 2 ^ (6 : ℕ) * C := by
    have hInt (k n : ℕ) (hk : k ≤ (0 : ℕ∞)) (hn : n ≤ (6 : ℕ∞)) :
        Integrable (fun v : V => ‖v‖ ^ k * ‖iteratedFDeriv ℝ n f v‖) := by
      have hk' : k = 0 := by exact_mod_cast (show (k : ℕ∞) = 0 from le_antisymm hk bot_le)
      subst k
      simpa only [pow_zero, one_mul] using (hD n (by exact_mod_cast hn)).norm
    have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le
      (K := 0) (N := 6) hf hInt (k := 0) (n := 6) (by simp) (by norm_num) ξ
    simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, Nat.cast_zero, mul_zero,
      zero_add, Finset.range_one, Finset.singleton_product, Finset.sum_map,
      Function.Embedding.sectR_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_left hJ (by positivity))
  let W (ξ : V) : ℝ := (1 + ‖ξ‖ ^ 2) * ‖𝓕 f ξ‖
  let A : ℝ := 8 * (1 + 2 ^ (6 : ℕ)) * C
  let g (ξ : V) : ℝ := ((1 + ‖ξ‖ ^ 2) ^ (2 : ℕ))⁻¹
  have hg : Integrable g := by
    have h : (Module.finrank ℝ V : ℝ) < 4 := by
      have h' : Module.finrank ℝ V < 4 := by omega
      exact_mod_cast h'
    have h' := integrable_rpow_neg_one_add_norm_sq (E := V) (μ := (volume : Measure V)) h
    refine h'.congr (ae_of_all _ fun ξ => ?_)
    change (1 + ‖ξ‖ ^ 2) ^ (-(4 : ℝ) / 2) = _
    rw [show -(4 : ℝ) / 2 = -(2 : ℝ) by norm_num, Real.rpow_neg (by positivity)]
    rw [show (1 + ‖ξ‖ ^ 2) ^ (2 : ℝ) = (1 + ‖ξ‖ ^ 2) ^ (2 : ℕ) from Real.rpow_natCast _ _]
  have hdom (ξ : V) : W ξ ≤ A * g ξ := by
    let a := ‖ξ‖ ^ (2 : ℕ)
    let v := ‖𝓕 f ξ‖
    have ha : 0 ≤ a := by positivity
    have hv : 0 ≤ v := norm_nonneg _
    have h₆ : a ^ (3 : ℕ) * v ≤ 2 ^ (6 : ℕ) * C := by
      have H := hbound₆ ξ
      simpa only [a, v, ← pow_mul] using H
    have hpoly : (1 + a) ^ (3 : ℕ) ≤ 8 * (1 + a ^ (3 : ℕ)) := by
      by_cases h : a ≤ 1
      · have hh := pow_le_pow_left₀ (show 0 ≤ 1 + a by positivity) (show 1 + a ≤ 2 by linarith) (3 : ℕ)
        nlinarith [pow_nonneg ha (3 : ℕ)]
      · have hh := pow_le_pow_left₀ (show 0 ≤ 1 + a by positivity) (show 1 + a ≤ 2*a by linarith) (3 : ℕ)
        nlinarith only [hh]
    have hm := mul_le_mul_of_nonneg_right hpoly hv
    have hV : v ≤ C := hbound₀ ξ
    change (1 + a) * v ≤ A * ((1 + a) ^ (2 : ℕ))⁻¹
    apply (le_div_iff₀ (by positivity : 0 < (1 + a) ^ (2 : ℕ))).2
    change _ ≤ 8 * (1 + (2 : ℝ) ^ (6 : ℕ)) * C
    have h' : (1 + a) * v * (1 + a) ^ 2 ≤ 8 * (v + a ^ 3 * v) := by
      convert hm using 1 <;> ring
    refine h'.trans ?_
    calc
      _ ≤ 8 * (C + 2 ^ (6 : ℕ) * C) :=
        mul_le_mul_of_nonneg_left (add_le_add hV h₆) (by norm_num)
      _ = _ := by ring
  have hWc : Continuous W := by dsimp [W]; fun_prop
  have hW : Integrable W :=
    (hg.const_mul A).mono' hWc.aestronglyMeasurable
      (ae_of_all _ fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [W]; positivity)]
        exact hdom ξ)
  refine ⟨hW, ?_, ?_⟩
  · rw [← integral_const_mul]
    exact integral_mono hW (hg.const_mul A) hdom
  · have hfF : Integrable (𝓕 f) := hW.mono' hcF.aestronglyMeasurable
      (ae_of_all _ fun ξ => by
        dsimp [W]
        rw [add_mul, one_mul]
        exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg ‖ξ‖) (norm_nonneg _)))
    intro x
    exact h₀.fourierInv_fourier_eq hfF hf.continuous.continuousAt

end
end Window.Pairs
