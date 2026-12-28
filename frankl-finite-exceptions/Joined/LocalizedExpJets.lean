module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped ContDiff

namespace Window.Pairs
noncomputable section

/-- The exponential term of §32.3 has simultaneous contrast and sum
derivative bounds on the fixed cutoff strip. A geometric envelope for
the amplitude derivatives suffices. -/
theorem localized_exp_jet_bound
    (A : ℝ → ℝ) (n : ℕ) (hA : ContDiff ℝ n A)
    (t w M R : ℝ) (hw : |w| ≤ 2) (hM : 1 ≤ M) (hR : 1 ≤ R)
    (hj : ∀ i ≤ n, ‖iteratedFDeriv ℝ i A t‖ ≤ M * R^i) :
    ‖iteratedFDeriv ℝ n (fun p : ℝ × ℝ => Real.exp (A p.1 * p.2)) (t,w)‖ ≤
      n.factorial * Real.exp (2*M) * (4*M*R)^n := by
  let π : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let ρ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let f : ℝ × ℝ → ℝ := A ∘ π
  let u : ℝ × ℝ → ℝ := fun p => f p * ρ p
  have hπ : ‖π‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
  have hρ : ‖ρ‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
  have hf : ContDiff ℝ n f := hA.comp π.contDiff
  have hu : ContDiff ℝ n u := hf.mul ρ.contDiff
  have hA₁ : |A t| ≤ M := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one] using hj 0 (by omega)
  have houter (i : ℕ) (_ : i ≤ n) : ‖iteratedFDeriv ℝ i Real.exp (u (t,w))‖ ≤ Real.exp (2*M) := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have h := iteratedDeriv_exp_const_mul i 1
    simp only [one_mul, one_pow] at h
    rw [h, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    change A t * w ≤ 2*M
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    nlinarith only [mul_le_mul hA₁ hw (abs_nonneg w) (show 0 ≤ M by linarith)]
  have hfst (i : ℕ) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i f (t,w)‖ ≤ M * R^i := by
    change ‖iteratedFDeriv ℝ i (A ∘ π) (t,w)‖ ≤ _
    rw [π.iteratedFDeriv_comp_right hA (t,w) (by exact_mod_cast hi)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hπ)).trans (hj i hi)
  have hsnd (i : ℕ) : ‖iteratedFDeriv ℝ i (⇑ρ) (t,w)‖ ≤ 2 := by
    rcases i with _ | i
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact hw
    rcases i with _ | i
    · rw [norm_iteratedFDeriv_one, ρ.fderiv]
      exact hρ.trans (by norm_num)
    · have hzero (j : ℕ) : iteratedFDeriv ℝ (j+2) (⇑ρ) = 0 := by
        induction j with
        | zero =>
          ext p v
          rw [iteratedFDeriv_succ_apply_left]
          have he : iteratedFDeriv ℝ 1 (⇑ρ) = fun _ => iteratedFDeriv ℝ 1 (⇑ρ) 0 := by
            funext z
            ext q
            simp [iteratedFDeriv_one_apply]
          rw [he]
          simp
        | succ j ih =>
          rw [show j+1+2 = (j+2)+1 by omega, iteratedFDeriv_succ_eq_comp_left, ih]
          ext p v
          simp
      simp [hzero i]
  have hinner (i : ℕ) (hip : 1 ≤ i) (hi : i ≤ n) :
      ‖iteratedFDeriv ℝ i u (t,w)‖ ≤ (4*M*R)^i := by
    refine (norm_iteratedFDeriv_mul_le hf ρ.contDiff (t,w) (by exact_mod_cast hi)).trans ?_
    have hb (j : ℕ) (hj' : j ∈ range (i+1)) :
        (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j f (t,w)‖ *
          ‖iteratedFDeriv ℝ (i-j) (⇑ρ) (t,w)‖ ≤
        i.choose j * (M * R^i * 2) := by
      have hji : j ≤ i := Nat.le_of_lt_succ (mem_range.mp hj')
      have hh := (hfst j (hji.trans hi)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hji) (by linarith))
      calc
        _ ≤ (i.choose j : ℝ) * (M*R^i) * 2 := by gcongr; exact hsnd _
        _ = _ := by ring
    refine (sum_le_sum hb).trans ?_
    rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_two]
    have hbase : 1 ≤ 2*M := by linarith
    have hpow : 2*M ≤ (2*M)^i := by simpa using pow_le_pow_right₀ hbase hip
    calc
      _ = (2*R)^i*(2*M) := by rw [mul_pow]; ring
      _ ≤ (2*R)^i*(2*M)^i := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by rw [← mul_pow]; congr 1; ring
  exact norm_iteratedFDeriv_comp_le (Real.contDiff_exp.of_le le_top) hu le_rfl
    (t,w) houter hinner

end
end Window.Pairs
