module

public import FixedProof.Compose.ScoreComparison
public import FixedProof.GaussianComparison

@[expose] public section

open Finset Last
open scoped BigOperators Pointwise

namespace Nonlinear
noncomputable section

/-- The two Gaussian readings keep their common tilt correction when
Lemma 58(b) is applied to their difference. -/
def linearReading (lam κ x : ℝ) : ℝ :=
  Curved.weight lam x - κ * Real.exp (-2 * lam * x ^ 2)

/-- The row readout uses the two scalar weights of Corollary 59 at
rates related by a factor of four. -/
theorem scalar_reading_eq (r : ℕ) (a κ y : ℝ) :
    scalarWeight r a y - κ * scalarWeight r (4 * a) y =
      linearReading (2 * (a * (r / ((r : ℝ) - 1)))) κ y := by
  unfold scalarWeight linearReading Curved.weight
  congr 1
  · congr 1
    ring
  · congr 1
    congr 1
    ring

theorem linear_reading_derivative {lam κ : ℝ} (hlam : 0 ≤ lam) (hκ : 0 ≤ κ) :
    Differentiable ℝ (linearReading lam κ) ∧
      ∀ x, |deriv (linearReading lam κ) x| ≤ (1 + 4 * κ) * lam * |x| := by
  obtain ⟨hf, hf'⟩ := gaussian_deriv_bound (show 0 ≤ lam / 2 by positivity)
  obtain ⟨hg, hg'⟩ := gaussian_deriv_bound (show 0 ≤ 2 * lam by positivity)
  have eq : linearReading lam κ = fun x =>
      Real.exp (-(lam / 2) * x ^ 2) - κ * Real.exp (-(2 * lam) * x ^ 2) := by
    funext x
    unfold linearReading Curved.weight
    rw [show -lam * x ^ 2 / 2 = -(lam / 2) * x ^ 2 by ring,
      show -2 * lam * x ^ 2 = -(2 * lam) * x ^ 2 by ring]
  rw [eq]
  refine ⟨hf.sub (hg.const_mul κ), fun x => ?_⟩
  rw [deriv_fun_sub (hf x) ((hg.const_mul κ) x), deriv_const_mul _ (hg x)]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_nonneg hκ]
  calc
    _ ≤ (2 * (lam / 2)) * |x| + κ * (2 * (2 * lam) * |x|) :=
      add_le_add (hf' x) (mul_le_mul_of_nonneg_left (hg' x) hκ)
    _ = _ := by ring

theorem linear_reading_comparison {n m d K L r t u : ℕ} (s : Frame r n t u d m K L)
    (f : Test n m d K ((r - 1) * L) L)
    {φ c : Fin n → ℝ} {ε₀ κd β : ℝ} (g : Mildly r n t u m φ ε₀ κd β)
    (h2t : 2 ≤ t) (hc : Centred m c) {rep : Finset ℕ}
    (hrep : rep ⊆ range r) (hrep2 : rep.card = 2)
    {A W : ℝ} (A0 : 0 < A) (cb : ∀ x, |c x| ≤ A)
    (W0 : 0 ≤ W) (hwW : ∀ x, wt m φ x ≤ W)
    {lam κ U E q δ : ℝ} (hlam : 0 ≤ lam) (hκ : 0 ≤ κ)
    (q1 : |((t - 1 : ℕ) : ℝ) / m - q| ≤ δ)
    (q2 : |((u + t - 1 : ℕ) : ℝ) / (n - m : ℕ) - q| ≤ δ)
    (hU : avg n m (fun σ => (f.cut σ : ℝ) ^ 4) ≤ U)
    (hE : avg n m (fun σ => ((f.cut σ : ℝ) - lin c (chain m d σ K)) ^ 2) ≤ E) :
    |(∑ i ∈ range r, dmean n m t u (tilt n m t u φ) (fun σ =>
      (f.rowCut (repN t u rep i) σ : ℝ) *
        linearReading lam κ (freeY m c (σ • holes n m t) (σ • reps n (u + t - 1))
          (σ • rowPos n m d (repN t u rep i) K)))) -
      (r : ℝ) * chainTestAvg f c (linearReading lam κ) -
      (1 - κ) * (q * ∑ x, φ x * c x)| ≤
    scoreComparisonError r ((1 + 4 * κ) * lam) (1 - κ)
      (tiltVariance r κd ε₀ φ) U (scoreEight m c) (designationGap m A κd W φ c)
      E (tiltShiftError m (n - m) κd β δ φ c) := by
  obtain ⟨diff, bound⟩ := linear_reading_derivative hlam hκ
  have h := Last.lemma58b s f g h2t hc hrep hrep2 A0 cb W0 hwW (linearReading lam κ)
    (by positivity : 0 ≤ (1 + 4 * κ) * lam) diff bound q1 q2 hU hE
  have v0 : linearReading lam κ 0 = 1 - κ := by simp [linearReading, Curved.weight]
  simpa only [v0] using h

end
end Nonlinear
