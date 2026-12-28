module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic
public import Joined.Window.Statements

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem lNorm_two_sqrt {Ω : Type*} (S : Finset Ω) (f : Ω → ℝ) :
    lNorm S 2 f = Real.sqrt (expectation S fun x => (f x)^2) := by
  simp only [lNorm,Real.sqrt_eq_rpow,Real.rpow_two,sq_abs]

private theorem normalize_expectation {Ω : Type*} (S : Finset Ω) (f : Ω → ℝ) :
    expectation S f = 𝔼 x ∈ S, f x :=
  (Finset.expect_eq_sum_div_card S f).symm

/-- Test the product form of §2.9 against a second centered function.
This retains both L² factors needed by (24.2). -/
theorem merger_overlap_bilinear_of_section_2_9 (h₂₉ :
    ∃ (C₀ : ℕ) (p₀ C : ℝ), 2 < p₀ ∧ 0 < C ∧
      ∀ m a b : ℕ, 0 < a → 0 < b → a ≤ 6*b → b ≤ 6*a →
        5*(a+b) ≤ 4*m → C₀ ≤ a+b →
      ∀ s ∈ ({2, p₀} : Finset ℝ),
        (∀ f : Row m → ℝ,
          let Q (j : ℕ) (X : Row m) := expectation (overlapSlice X b j) f
          lNorm (slice m a) s (fun X => Q 1 X - Q 0 X) ≤
            C / ((a : ℝ) + b) * lNorm (slice m b) s f) ∧
        ∀ (u v : ℕ) (S : Finset (Fin u)) (T : Finset (Fin v))
          (M : Fin u → Fin v → ℝ), UniformMarkov S T M →
          ∀ f : Row m × Fin v → ℝ,
            let Q (j : ℕ) (X : Row m × Fin u) :=
              expectation (overlapSlice X.1 b j)
                (fun Y => ∑ y ∈ T, M X.2 y * f (Y, y))
            lNorm (slice m a ×ˢ S) s (fun X => Q 1 X - Q 0 X) ≤
              C / ((a : ℝ) + b) * lNorm (slice m b ×ˢ T) s f) :
    ∃ (C₀ : ℕ) (C : ℝ), 0 < C ∧
      ∀ (m a b u v : ℕ), 0 < a → 0 < b → a ≤ 6*b → b ≤ 6*a →
        5*(a+b) ≤ 4*m → C₀ ≤ a+b →
      ∀ (S : Finset (Fin u)) (T : Finset (Fin v)) (M : Fin u → Fin v → ℝ),
        UniformMarkov S T M →
      ∀ (f : Row m × Fin u → ℝ) (g : Row m × Fin v → ℝ),
        let Q (j : ℕ) (X : Row m × Fin u) := expectation (overlapSlice X.1 b j)
          (fun Y => ∑ y ∈ T, M X.2 y * g (Y,y))
        |expectation (slice m a ×ˢ S) (fun X => f X * (Q 1 X - Q 0 X))| ≤
          C / ((a : ℝ) + b) * lNorm (slice m a ×ˢ S) 2 f *
            lNorm (slice m b ×ˢ T) 2 g := by
  obtain ⟨C₀,p,C,hp,hC,h⟩ := h₂₉
  refine ⟨C₀,C,hC,?_⟩
  intro m a b u v ha hb hab hba hm hC₀ S T M hM f g Q
  let W := slice m a ×ˢ S
  let V := slice m b ×ˢ T
  let H (X : Row m × Fin u) := Q 1 X - Q 0 X
  let L := C / ((a : ℝ) + b)
  have hOp := (h m a b ha hb hab hba hm hC₀ 2 (by simp)).2 u v S T M hM g
  change lNorm W 2 H ≤ L * lNorm V 2 g at hOp
  have hF : 0 ≤ lNorm W 2 f := by rw [lNorm_two_sqrt]; positivity
  have hF₂ : 0 ≤ expectation W (fun x => (f x)^2) := by
    rw [normalize_expectation]
    exact expect_nonneg fun _ _ => sq_nonneg _
  have hH₂ : 0 ≤ expectation W (fun x => (H x)^2) := by
    rw [normalize_expectation]
    exact expect_nonneg fun _ _ => sq_nonneg _
  have hCS : |expectation W (fun x => f x * H x)| ≤ lNorm W 2 f * lNorm W 2 H := by
    simp only [lNorm_two_sqrt]
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow,Real.sq_sqrt hF₂,Real.sq_sqrt hH₂]
    simpa only [normalize_expectation] using expect_mul_sq_le_sq_mul_sq W f H
  calc
    _ ≤ lNorm W 2 f * lNorm W 2 H := hCS
    _ ≤ lNorm W 2 f * (L * lNorm V 2 g) := mul_le_mul_of_nonneg_left hOp hF
    _ = _ := by ring

/-- Averaging a private pass coin gives a [0,1]-valued test. Its
centered square norm is bounded by the Bernoulli survival variance. -/
theorem merger_bounded_test_centered_l2 {Ω : Type*} (S : Finset Ω)
    (hS : S.Nonempty) (f : Ω → ℝ) (hf : ∀ x ∈ S, f x ∈ Set.Icc 0 1) :
    let p := expectation S f
    (lNorm S 2 (fun x => f x - p))^2 ≤ p * (1-p) := by
  intro p
  rw [lNorm_two_sqrt,Real.sq_sqrt (by
    rw [normalize_expectation]; exact expect_nonneg fun _ _ => sq_nonneg _)]
  have he (x : Ω) : (f x - p)^2 = (f x)^2 - 2*p*f x + p^2 := by ring
  simp_rw [he,normalize_expectation,expect_add_distrib,expect_sub_distrib,← mul_expect,
    expect_const hS]
  change (𝔼 x ∈ S, (f x)^2) - 2*p*(𝔼 x ∈ S, f x) + p^2 ≤ _
  have hp : (𝔼 x ∈ S, f x) = p := (normalize_expectation S f).symm
  have hSq : (𝔼 x ∈ S, (f x)^2) ≤ (𝔼 x ∈ S, f x) := by
    apply expect_le_expect
    intro x hx
    have H := hf x hx
    nlinarith [mul_nonneg H.1 (sub_nonneg.mpr H.2)]
  rw [hp] at hSq ⊢
  linarith only [hSq]

end WindowRanks
