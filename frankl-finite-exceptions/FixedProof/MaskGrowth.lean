module

public import FixedProof.SaturationBounds
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.Calculus.Deriv.ZPow

@[expose] public section

open Finset Set Function
open scoped ContDiff

namespace Nonlinear

@[fun_prop] theorem transition_growth : Function.HasTemperateGrowth Real.smoothTransition := by
  refine ⟨Real.smoothTransition.contDiff, fun n => ?_⟩
  obtain ⟨C, _, hC⟩ := smoothTransition_bounded_derivatives n
  exact ⟨0, C, fun x => by simpa using hC n le_rfl x⟩

@[fun_prop] theorem saturation_growth : Function.HasTemperateGrowth saturation := by
  refine ⟨smooth_saturation, fun n => ?_⟩
  obtain ⟨C, _, hC⟩ := saturation_bounded_derivatives n
  exact ⟨0, C, fun x => by simpa using hC n le_rfl x⟩

theorem ratioDenom_lower {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∀ x : ℝ, c < ratioDenom δ x := by
  let h := δ ^ 2 / 2
  let C := δ ^ 2 * Real.smoothTransition (1 / 2)
  have C0 : 0 < C := mul_pos (by positivity)
    (Real.smoothTransition.pos_of_pos (by norm_num))
  have h0 : 0 < h := by dsimp [h]; positivity
  refine ⟨min h C / 2, by positivity, fun x => ?_⟩
  rcases le_total h (x ^ 2) with hx | hx
  · have h₁ : h ≤ ratioDenom δ x := hx.trans
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Real.smoothTransition.nonneg _)))
    exact (half_lt_self (lt_min h0 C0)).trans_le ((min_le_left _ _).trans h₁)
  · have harg : 1 / 2 ≤ 1 - x ^ 2 / δ ^ 2 := by
      have q : x ^ 2 / δ ^ 2 ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr
        (by dsimp [h] at hx; linarith)
      linarith
    have h₁ : C ≤ ratioDenom δ x :=
      (mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone harg) (sq_nonneg _)).trans
        (le_add_of_nonneg_left (sq_nonneg _))
    exact (half_lt_self (lt_min h0 C0)).trans_le ((min_le_right _ _).trans h₁)

theorem temperate_reciprocal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : f.HasTemperateGrowth) {c : ℝ} (hc : 0 < c) (h : ∀ x, c < f x) :
    (fun x => (f x)⁻¹).HasTemperateGrowth := by
  apply hf.comp' (g := Inv.inv) (t := Ioi c)
  · rintro y ⟨x, rfl⟩; exact h x
  · exact isOpen_Ioi.uniqueDiffOn
  · exact contDiffOn_id.inv fun x hx => (hc.trans hx).ne'
  · intro N
    let A := max (1 : ℝ) c⁻¹
    have A1 : 1 ≤ A := le_max_left _ _
    have A0 : 0 ≤ A := zero_le_one.trans A1
    refine ⟨0, N.factorial * A ^ (N + 1), by positivity, fun n hn x hx => ?_⟩
    have x0 : 0 < x := hc.trans hx
    have hi : x⁻¹ ≤ A := ((inv_le_inv₀ x0 hc).mpr hx.le).trans (le_max_right _ _)
    rw [iteratedFDerivWithin_of_isOpen n isOpen_Ioi hx, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_eq_iterate, iter_deriv_inv]
    have eq : (-1 - (n : ℤ)) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [eq, zpow_neg, zpow_natCast]
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_one, pow_zero]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ)),
      norm_inv, Real.norm_eq_abs, abs_of_pos (pow_pos x0 _), ← inv_pow]
    apply mul_le_mul
    · exact_mod_cast Nat.factorial_le hn
    · exact (pow_le_pow_left₀ (inv_nonneg.mpr x0.le) hi _).trans
        (pow_le_pow_right₀ A1 (by omega))
    · positivity
    · positivity

@[fun_prop] theorem ratioDenom_growth (δ : ℝ) : (ratioDenom δ).HasTemperateGrowth := by
  unfold ratioDenom
  have h1 : (fun x : ℝ => x ^ 2).HasTemperateGrowth := by fun_prop
  have h2 : (fun x : ℝ => 1 - x ^ 2 / δ ^ 2).HasTemperateGrowth := by
    simp_rw [div_eq_mul_inv]
    fun_prop
  exact h1.add ((HasTemperateGrowth.const _).mul (transition_growth.comp h2))

theorem mask_growth {r : ℕ} {δ : ℝ} (hδ : 0 < δ) (α' α : ℝ) (i : Fin r) :
    (mask δ α' α i).HasTemperateGrowth := by
  obtain ⟨c, hc, h⟩ := ratioDenom_lower hδ
  have hinv := temperate_reciprocal (ratioDenom_growth δ) hc h
  have coord (j : Fin r) : (fun x : Fin r → ℝ => x j).HasTemperateGrowth :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j).hasTemperateGrowth
  have hinv' : (fun x : Fin r → ℝ => (ratioDenom δ (x i))⁻¹).HasTemperateGrowth :=
    hinv.comp (coord i)
  have hr : (fun x : Fin r → ℝ => radiusMask δ (x i)).HasTemperateGrowth := by
    simp only [radiusMask, div_eq_mul_inv]
    have h := ((coord i).pow 2).sub (HasTemperateGrowth.const (δ ^ 2))
    exact transition_growth.comp (h.mul (HasTemperateGrowth.const (3 * δ ^ 2)⁻¹))
  have hj (j : Fin r) : (fun x : Fin r → ℝ => ratioMask δ α' α (x i) (x j)).HasTemperateGrowth := by
    simp only [ratioMask, div_eq_mul_inv]
    have h := (HasTemperateGrowth.const (α ^ 2)).sub (((coord j).pow 2).mul hinv')
    exact transition_growth.comp (h.mul (HasTemperateGrowth.const (α ^ 2 - α' ^ 2)⁻¹))
  classical
  unfold mask
  apply hr.mul
  generalize (univ : Finset (Fin r)).erase i = s
  induction s using Finset.induction_on with
  | empty => simp [HasTemperateGrowth.const]
  | @insert j s hjs hs =>
    simp only [prod_insert hjs]
    exact (hj j).mul hs

theorem slope_growth (C₀ : ℝ) : (slope C₀).HasTemperateGrowth := by
  have h := Function.hasTemperateGrowth_one_add_norm_sq_rpow (H := ℝ) (1 / 2)
  have h' : (fun x : ℝ => Real.sqrt (1 + x ^ 2)).HasTemperateGrowth := by
    simpa only [Real.norm_eq_abs, sq_abs, Real.sqrt_eq_rpow] using h
  exact (HasTemperateGrowth.const C₀).mul h'

end Nonlinear
