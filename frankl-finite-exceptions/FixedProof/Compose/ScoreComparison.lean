module

public import FixedProof.Compose.L58b
public import FixedProof.Compose.TiltMoments
public import FixedProof.Compose.EvenTest
public import FixedProof.Compose.TrueMoments
public import FixedProof.Compose.Residual

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last

variable {n m d K L r t u : ℕ}

noncomputable def chainTestAvg {n m d K B L : ℕ} (f : Test n m d K B L)
    (c : Fin n → ℝ) (p : ℝ → ℝ) : ℝ :=
  avg n m (fun σ => (f.cut σ : ℝ) * p (lin c (chain m d σ K) / √m))

noncomputable def scalarGaussian (r : ℕ) (a y : ℝ) : ℝ :=
  Real.exp (-a * ((r : ℝ) / ((r : ℝ) - 1)) * y ^ 2)

noncomputable def scoreEight (m : ℕ) (c : Fin n → ℝ) : ℝ :=
  ((1024 : ℕ) : ℝ) * ((((2 : ℕ) : ℝ) + ((16 : ℕ).factorial : ℝ)) *
    Real.exp ((4 : ℕ) : ℝ)) * (normSq c / m) ^ 4

noncomputable def designationGap (m : ℕ) (A κ W : ℝ) (φ c : Fin n → ℝ) : ℝ :=
  ((16 : ℕ) : ℝ) * side4Bounded A κ (min W (1 + √(normSq φ))) φ c / m ^ 2

noncomputable def scoreComparisonError (r : ℕ) (C p₀ V U J G E D : ℝ) : ℝ :=
  r * (√(√(1 + V) * √U) * √(C ^ 2 * (((2 : ℕ) : ℝ) * G + ((8 : ℕ) : ℝ) * (√(√(1 + V) * √J) * √G))) +
    √V * √(((2 : ℕ) : ℝ) * p₀ ^ 2 * E + ((2 : ℕ) : ℝ) * C ^ 2 * (√U * √J))) + |p₀| * D

noncomputable def tiltShiftError (m N : ℕ) (κ β δ : ℝ) (φ c : Fin n → ℝ) : ℝ :=
  (((16 : ℕ) : ℝ) * β * κ + ((4 : ℕ) : ℝ) * κ / m + ((4 : ℕ) : ℝ) * κ / N + ((2 : ℕ) : ℝ) * δ) * (√(normSq c) * √(normSq φ))

/-- Lemma 58(b) with finite errors. The test is covered when its derivative is bounded
by `C * |x|`, in particular for an even test with bounded second derivative. -/
theorem lemma58b (s : Frame r n t u d m K L)
    (f : Test n m d K ((r - 1) * L) L)
    {φ c : Fin n → ℝ} {ε₀ κ β : ℝ} (g : Mildly r n t u m φ ε₀ κ β)
    (h2t : 2 ≤ t) (hc : Centred m c) {rep : Finset ℕ}
    (hrep : rep ⊆ range r) (hrep2 : rep.card = 2)
    {A W : ℝ} (A0 : 0 < A) (cb : ∀ x, |c x| ≤ A)
    (W0 : 0 ≤ W) (hwW : ∀ x, wt m φ x ≤ W)
    (p : ℝ → ℝ) {C U E q δ : ℝ} (hC : 0 ≤ C) (hp : Differentiable ℝ p)
    (hpd : ∀ x, |deriv p x| ≤ C * |x|)
    (q1 : |((t - 1 : ℕ) : ℝ) / m - q| ≤ δ)
    (q2 : |((u + t - 1 : ℕ) : ℝ) / (n - m : ℕ) - q| ≤ δ)
    (hU : avg n m (fun σ => (f.cut σ : ℝ) ^ 4) ≤ U)
    (hE : avg n m (fun σ => ((f.cut σ : ℝ) - lin c (chain m d σ K)) ^ 2) ≤ E) :
    |(∑ i ∈ range r, dmean n m t u (tilt n m t u φ) (fun σ =>
      (f.rowCut (repN t u rep i) σ : ℝ) *
        p (freeY m c (σ • holes n m t) (σ • reps n (u + t - 1))
          (σ • rowPos n m d (repN t u rep i) K)))) -
      (r : ℝ) * chainTestAvg f c p -
      p 0 * (q * ∑ x, φ x * c x)| ≤
    scoreComparisonError r C (p 0) (tiltVariance r κ ε₀ φ) U (scoreEight m c)
      (designationGap m A κ W φ c) E (tiltShiftError m (n - m) κ β δ φ c) := by
  have hD (i : ℕ) : repN t u rep i = u + t - 1 ∨ repN t u rep i = 0 := by
    rw [repN_cases]
    split <;> simp
  have m0 : 0 < m := by have := s.hm; have := s.ht; omega
  have hV : avg n m (fun σ => (lin c (chain m d σ K) / √m) ^ 8) ≤ scoreEight m c := by
    have ceil : ⌈(8 : ℝ)⌉₊ = 8 := by norm_num
    simpa only [scoreEight, LastTools.momC, ceil, Nat.cast_ofNat] using
      avg_true_eighth (d := d) (K := K) hc m0
  have hquad (x : ℝ) : |p x - p 0| ≤ C * x ^ 2 := by
    simpa only [sub_zero, abs_zero, mul_zero, add_zero, mul_assoc, ← sq, sq_abs] using
      score_test_step hC hp hpd x 0
  refine lemma58b_estimate s f g h2t hc hrep hrep2 p hC (score_test_step hC hp hpd) q1 q2
    (test_residual _ _ p hquad hU hV hE) (fun i _ => tilted_cut_second s f g (hD i) hU)
    (fun i _ => tilted_score_four s g (hD i) hV) ?_
  intro i _
  unfold designationGap
  have lower : 0 ≤ min W (1 + √(normSq φ)) := le_min W0 (by positivity)
  have hb : ∀ x, wt m φ x ≤ min W (1 + √(normSq φ)) :=
    fun x => le_min (hwW x) (wt_le m φ x)
  refine le_trans (le_of_eq ?_) (lemma58a_bounded s g h2t hc A0 cb rep i
    lower (min_le_right _ _) hb)
  exact avg_congr fun σ _ => by
    congr 1
    ring

end Last
