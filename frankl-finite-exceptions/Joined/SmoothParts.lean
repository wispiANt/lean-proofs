module

public import Joined.FiniteSmoothSum
public import Joined.GaussianVariance
public import Joined.SmoothSlice

@[expose] public section

open Finset MeasureTheory ProbabilityTheory LastTools
open scoped BigOperators NNReal

namespace Window

/-- The three classical derivatives used in the smooth comparison. -/
def SmoothTest (f : ℝ → ℝ) : Prop :=
  ∃ f₁ f₂ f₃ : ℝ → ℝ, ∀ x,
    HasDerivAt f (f₁ x) x ∧ HasDerivAt f₁ (f₂ x) x ∧ HasDerivAt f₂ (f₃ x) x ∧
      |f₂ x| ≤ 1 ∧ |f₃ x| ≤ 1

noncomputable def gaussianMean (σ : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ z, f (σ * z) ∂(ProbabilityTheory.gaussianReal 0 1)

noncomputable def smoothError {n k : ℕ} (b : Fin n → ℝ) : ℝ :=
  (k : ℝ) / n * (∑ i, |b i|^3) + sliceVariance k (score b) / n

def Stmt_2_12 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    (∀ (n k : ℕ), 2 * k ≤ n → ∀ (b : Fin n → ℝ), Centered b →
      ∀ f : ℝ → ℝ, SmoothTest f →
        |expectation (slice n k) (fun X => f (score b X)) -
          gaussianMean (Real.sqrt (sliceVariance k (score b))) f| ≤
            C * smoothError (k := k) b) ∧
    (∀ (q : ℕ) (n k : Fin q → ℕ) (b : (i : Fin q) → Fin (n i) → ℝ),
      (∀ i, 2 * k i ≤ n i ∧ Centered (b i)) →
      ∀ f : ℝ → ℝ, SmoothTest f →
        |expectation (Fintype.piFinset fun i => slice (n i) (k i))
          (fun X => f (∑ i, score (b i) (X i))) -
          gaussianMean (Real.sqrt (∑ i, sliceVariance (k i) (score (b i)))) f| ≤
            C * ∑ i, smoothError (k := k i) (b i)) ∧
    (∀ σ σ₁ : ℝ, 0 ≤ σ → 0 ≤ σ₁ → ∀ f : ℝ → ℝ, SmoothTest f →
      |gaussianMean σ f - gaussianMean σ₁ f| ≤ |σ^2 - σ₁^2| / 2)

end Window

namespace WindowCompare

open Window

private theorem smooth_test_growth {f f₁ f₂ : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (hf₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (h₂ : ∀ x, |f₂ x| ≤ 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C * (1 + |x|)^2 := by
  have hb (x : ℝ) : |f₂ x| ≤ (1 : ℝ) * (1 + |x|)^0 := by simpa using h₂ x
  have h := growth_of_deriv hf (show 0 ≤ |f₁ 0| + 1 by positivity)
    (growth_of_deriv hf₁ zero_le_one hb)
  exact ⟨|f 0| + (|f₁ 0| + 1), by positivity, h⟩

set_option maxHeartbeats 1500000 in

theorem smooth_normal_parts {q : ℕ} (n k : Fin q → ℕ)
    (b : (i : Fin q) → Fin (n i) → ℝ)
    (h : ∀ i, 2 * k i ≤ n i ∧ Centered (b i)) {f f₁ f₂ f₃ : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (hf₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (hf₂ : ∀ x, HasDerivAt f₂ (f₃ x) x) (h₂ : ∀ x, |f₂ x| ≤ 1) (h₃ : ∀ x, |f₃ x| ≤ 1) :
    |expectation (Fintype.piFinset fun i => slice (n i) (k i))
      (fun X => f (∑ i, score (b i) (X i))) -
      gaussianMean (Real.sqrt (∑ i, sliceVariance (k i) (score (b i)))) f| ≤
        7 * ∑ i, smoothError (k := k i) (b i) := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  let v (i : Fin q) : ℝ≥0 := ⟨sliceVariance (k i) (score (b i)), by
    unfold sliceVariance expectation
    positivity⟩
  let e (i : Fin q) := 7 * smoothError (k := k i) (b i)
  let S (i : Fin q) := slice (n i) (k i)
  have hS (i : Fin q) : (S i).Nonempty := powersetCard_nonempty.mpr
    (by simpa using (show k i ≤ n i by have := (h i).1; omega))
  have hc (i : Fin q) (t : ℝ) :
      |(𝔼 X ∈ S i, f (t + score (b i) X)) - (∫ z, f (t + z) ∂gaussianReal 0 (v i))| ≤ e i := by
    have h₀ (x : ℝ) : HasDerivAt (fun y => f (t + y)) (f₁ (t + x)) x := by
      simpa only [mul_one, Function.comp_def] using (hf (t + x)).comp x ((hasDerivAt_id x).const_add t)
    have h₁ (x : ℝ) : HasDerivAt (fun y => f₁ (t + y)) (f₂ (t + x)) x := by
      simpa only [mul_one, Function.comp_def] using (hf₁ (t + x)).comp x ((hasDerivAt_id x).const_add t)
    have h₂' (x : ℝ) : HasDerivAt (fun y => f₂ (t + y)) (f₃ (t + x)) x := by
      simpa only [mul_one, Function.comp_def] using (hf₂ (t + x)).comp x ((hasDerivAt_id x).const_add t)
    have htrans : Continuous (fun z : ℝ => f (t + z)) := by fun_prop
    rw [gaussian_integral_scaled (v i) htrans, expect_eq_sum_div_card]
    change |expectation (slice (n i) (k i)) (fun X => f (t + score (b i) X)) -
      (∫ z, f (t + Real.sqrt (sliceVariance (k i) (score (b i))) * z) ∂gau)| ≤
        7 * smoothError (k := k i) (b i)
    exact smooth_normal_slice (n := n i) (k := k i) (h i).1 (b i) (h i).2
      (f := fun y => f (t + y)) (f₁ := fun y => f₁ (t + y)) (f₂ := fun y => f₂ (t + y))
      (f₃ := fun y => f₃ (t + y)) h₀ h₁ h₂' (fun x => h₂ (t + x)) (fun x => h₃ (t + x))
  have hh := finite_smooth_sum q S (fun i => score (b i)) v e f hS hcont
    (smooth_test_growth hf hf₁ h₂) hc 0
  simp only [zero_add] at hh
  rw [gaussian_integral_scaled (∑ i, v i) hcont, expect_eq_sum_div_card] at hh
  have hv : ((∑ i, v i : ℝ≥0) : ℝ) = ∑ i, sliceVariance (k i) (score (b i)) := by
    push_cast
    rfl
  rw [hv] at hh
  simpa only [e, ← mul_sum, S, gaussianMean, expectation] using hh

theorem smooth_normal : Window.Stmt_2_12 := by
  refine ⟨7, by norm_num, ?_, ?_, ?_⟩
  · intro n k hk b hb f hf
    obtain ⟨f₁, f₂, f₃, h⟩ := hf
    exact smooth_normal_slice hk b hb (fun x => (h x).1) (fun x => (h x).2.1)
      (fun x => (h x).2.2.1) (fun x => (h x).2.2.2.1) (fun x => (h x).2.2.2.2)
  · intro q n k b h f hf
    obtain ⟨f₁, f₂, f₃, ht⟩ := hf
    exact smooth_normal_parts n k b h (fun x => (ht x).1) (fun x => (ht x).2.1)
      (fun x => (ht x).2.2.1) (fun x => (ht x).2.2.2.1) (fun x => (ht x).2.2.2.2)
  · intro σ τ hσ hτ f hf
    obtain ⟨f₁, f₂, f₃, h⟩ := hf
    exact gaussian_variance_comparison hσ hτ (fun x => (h x).1) (fun x => (h x).2.1)
      (continuous_iff_continuousAt.mpr fun x => (h x).2.2.1.continuousAt)
      (fun x => (h x).2.2.2.1)

def SmoothNormalStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    (∀ (n k : ℕ), 2 * k ≤ n → ∀ (b : Fin n → ℝ), Centered b →
      ∀ f : ℝ → ℝ, SmoothTest f →
        |expectation (slice n k) (fun X => f (score b X)) -
          gaussianMean (Real.sqrt (sliceVariance k (score b))) f| ≤
            C * smoothError (k := k) b) ∧
    (∀ (q : ℕ) (n k : Fin q → ℕ) (b : (i : Fin q) → Fin (n i) → ℝ),
      (∀ i, 2 * k i ≤ n i ∧ Centered (b i)) →
      ∀ f : ℝ → ℝ, SmoothTest f →
        |expectation (Fintype.piFinset fun i => slice (n i) (k i))
          (fun X => f (∑ i, score (b i) (X i))) -
          gaussianMean (Real.sqrt (∑ i, sliceVariance (k i) (score (b i)))) f| ≤
            C * ∑ i, smoothError (k := k i) (b i)) ∧
    (∀ σ σ₁ : ℝ, 0 ≤ σ → 0 ≤ σ₁ → ∀ f : ℝ → ℝ, SmoothTest f →
      |gaussianMean σ f - gaussianMean σ₁ f| ≤ |σ^2 - σ₁^2| / ((1 : ℝ) + 1))

theorem smooth_normal_comparison : SmoothNormalStatement := by
  simpa only [SmoothNormalStatement, Window.Stmt_2_12, one_add_one_eq_two] using smooth_normal

end WindowCompare
