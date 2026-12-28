module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fin.Tuple.Finset
public import Joined.GaussianSum

@[expose] public section

open Finset MeasureTheory ProbabilityTheory LastTools
open scoped BigOperators NNReal

namespace WindowCompare

private theorem expect_pi_cons {q : ℕ} {Ω : Fin (q + 1) → Type*}
    (S : ∀ i, Finset (Ω i)) (g : (∀ i, Ω i) → ℝ) :
    (𝔼 X ∈ Fintype.piFinset S, g X) =
      𝔼 x ∈ S 0, 𝔼 X ∈ Fintype.piFinset (Fin.tail S), g (Fin.cons x X) := by
  classical
  rw [← expect_product']
  apply expect_equiv (Fin.consEquiv Ω).symm
  · intro X
    rw [Fin.mem_piFinset_iff_zero_tail, mem_product]
    rfl
  · intro X _
    change g X = g ((Fin.consEquiv Ω) ((Fin.consEquiv Ω).symm X))
    rw [Equiv.apply_symm_apply]

private theorem finite_mean_norm_le {Ω : Type*} (S : Finset Ω) (hS : S.Nonempty)
    {f g : Ω → ℝ} (e : ℝ) (h : ∀ x ∈ S, |f x - g x| ≤ e) :
    |(𝔼 x ∈ S, f x) - 𝔼 x ∈ S, g x| ≤ e := by
  rw [← expect_sub_distrib]
  exact (abs_expect_le _ _).trans ((expect_le_expect h).trans_eq (expect_const hS e))

private theorem integral_finite_mean {Ω : Type*} (S : Finset Ω) {v : ℝ≥0}
    (F : Ω → ℝ → ℝ) (hF : ∀ x ∈ S, Integrable (F x) (gaussianReal 0 v)) :
    (𝔼 x ∈ S, ∫ z, F x z ∂gaussianReal 0 v) =
      ∫ z, (𝔼 x ∈ S, F x z) ∂gaussianReal 0 v := by
  simp only [expect_eq_sum_div_card, div_eq_inv_mul]
  rw [integral_const_mul, integral_finsetSum _ hF]

/-- Replace the independent summands one at a time, applying each marginal
comparison to every translation of the test. Gaussian variances add. -/
theorem finite_smooth_sum :
    ∀ (q : ℕ) {Ω : Fin q → Type*} (S : ∀ i, Finset (Ω i)) (u : ∀ i, Ω i → ℝ)
    (v : Fin q → ℝ≥0) (e : Fin q → ℝ) (f : ℝ → ℝ),
    (∀ i, (S i).Nonempty) → Continuous f →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C * (1 + |x|)^2) →
    (∀ i t, |(𝔼 x ∈ S i, f (t + u i x)) -
      (∫ z, f (t + z) ∂gaussianReal 0 (v i))| ≤ e i) →
    ∀ t, |(𝔼 X ∈ Fintype.piFinset S, f (t + (∑ i, u i (X i)))) -
      (∫ z, f (t + z) ∂gaussianReal 0 (∑ i, v i))| ≤ ∑ i, e i := by
  intro q
  induction q with
  | zero =>
    intro Ω S u v e f hS hf hg hc t
    have hP : (Fintype.piFinset S).Nonempty := ⟨fun i => Fin.elim0 i, Fintype.mem_piFinset.mpr (fun i => Fin.elim0 i)⟩
    simp only [Finset.univ_eq_empty, sum_empty, add_zero, expect_const hP,
      gaussianReal_zero_var, integral_dirac (f := fun z : ℝ => f (t + z)),
      sub_self, abs_zero, le_refl]
  | succ q ih =>
    intro Ω S u v e f hS hf hg hc t
    obtain ⟨C, hC, hCf⟩ := hg
    let R := Fintype.piFinset (Fin.tail S)
    have hR : R.Nonempty := by
      choose x hx using hS
      exact ⟨Fin.tail x, Fintype.mem_piFinset.mpr (fun i => hx i.succ)⟩
    let V : ℝ≥0 := ∑ i : Fin q, v i.succ
    let E : ℝ := ∑ i : Fin q, e i.succ
    let U (X : ∀ i : Fin q, Ω i.succ) := ∑ i : Fin q, u i.succ (X i)
    let G (z : ℝ) := 𝔼 X ∈ R, f (t + z + U X)
    let H (z : ℝ) := ∫ y, f (t + z + y) ∂gaussianReal 0 V
    let μ := gaussianReal 0 (v 0)
    have hsplit :
        (𝔼 X ∈ Fintype.piFinset S, f (t + (∑ i, u i (X i)))) =
          𝔼 x ∈ S 0, G (u 0 x) := by
      rw [expect_pi_cons]
      apply expect_congr rfl
      intro x _
      apply expect_congr rfl
      intro X _
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, U, add_assoc]
    have hfirst : |(𝔼 x ∈ S 0, G (u 0 x)) - (∫ z, G z ∂μ)| ≤ e 0 := by
      have hint (X : ∀ i : Fin q, Ω i.succ) :
          Integrable (fun z => f (t + z + U X)) μ := by
        have h := integrable_gaussian_quadratic (v 0) hf hC hCf (t + U X)
        simpa only [add_assoc, add_comm, add_left_comm] using h
      unfold G
      rw [expect_comm, ← integral_finite_mean R (fun X z => f (t + z + U X)) (fun X _ => hint X)]
      apply finite_mean_norm_le R hR
      intro X _
      simpa only [add_assoc, add_comm, add_left_comm] using hc 0 (t + U X)
    have hG : Integrable G μ := by
      unfold G
      simp only [expect_eq_sum_div_card, div_eq_inv_mul]
      apply Integrable.const_mul
      apply integrable_finsetSum
      intro X _
      have h := integrable_gaussian_quadratic (v 0) hf hC hCf (t + U X)
      simpa only [add_assoc, add_comm, add_left_comm] using h
    have hft : Continuous (fun x => f (t + x)) := by fun_prop
    have hCg := growth_affine hC hCf t 1
    have hC' : 0 ≤ C * (1 + |t| + |(1 : ℝ)|)^2 := by positivity
    have hb' : ∀ x, |f (t + x)| ≤ C * (1 + |t| + |(1 : ℝ)|)^2 * (1 + |x|)^2 := by
      simpa only [one_mul] using hCg
    have hH : Integrable H μ := by
      simpa only [H, μ, add_assoc] using
        (gaussian_integrable_add (v 0) V hft hC' hb').integral_prod_left
    have hsecond : |(∫ z, G z ∂μ) - ∫ z, H z ∂μ| ≤ E := by
      rw [← integral_sub hG hH, ← Real.norm_eq_abs]
      simpa using norm_integral_le_of_norm_le (f := fun z => G z - H z)
        (integrable_const (μ := μ) E)
        (Filter.Eventually.of_forall fun z => by
          simpa only [Real.norm_eq_abs, G, H, U, V, E, R, Fin.tail] using
            ih (Fin.tail S) (Fin.tail u) (Fin.tail v) (Fin.tail e) f
              (fun i => hS i.succ) hf ⟨C, hC, hCf⟩ (fun i => hc i.succ) (t + z))
    have hmerge : (∫ z, H z ∂μ) = ∫ y, f (t + y) ∂gaussianReal 0 (∑ i, v i) := by
      rw [Fin.sum_univ_succ]
      simpa only [H, μ, V, add_assoc] using gaussian_integral_add (v 0) V hft hC' hb'
    rw [hsplit, ← hmerge, Fin.sum_univ_succ]
    exact (abs_sub_le _ _ _).trans (add_le_add hfirst hsecond)

end WindowCompare
