module

public import FixedProof.Compose.GaussianComp
public import FixedProof.Compose.ScoreComparison

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last
open Last.Comp

set_option maxHeartbeats 2000000 in
/-- Corollary 59, with finite composition and tilted-score errors. The exponent of
the scalar Gaussian is `a * r / (r - 1)`, covering both weights from the paper. -/
theorem corollary59 {r : ℕ} {A lo hi : ℝ} (hl : 0 < lo) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ}, lo ≤ a → a ≤ hi → ∀ {n m d K L t u : ℕ} {c φ : Fin n → ℝ}
    {S h ε ε₀ κ β q δ U₄ E : ℝ}
    (U : Long r n t u d m K L c S h A) (f : Test n m d K ((r - 1) * L) L)
    (g : Mildly r n t u m φ ε₀ κ β) (h2t : 2 ≤ t)
    {rep : Finset ℕ} (hrep : rep ⊆ range r) (hrep2 : rep.card = 2)
    {W : ℝ} (W0 : 0 ≤ W) (hwW : ∀ x, wt m φ x ≤ W)
    (q1 : |((t - 1 : ℕ) : ℝ) / m - q| ≤ δ)
    (q2 : |((u + t - 1 : ℕ) : ℝ) / (n - m : ℕ) - q| ≤ δ)
    (hU : avg n m (fun σ => (f.cut σ : ℝ) ^ 4) ≤ U₄)
    (hE : avg n m (fun σ => ((f.cut σ : ℝ) - lin c (chain m d σ K)) ^ 2) ≤ E)
    (hmom : ∀ i < r, dmean n m t u (tilt n m t u φ)
      (fun σ => (f.rowCut (repN t u rep i) σ : ℝ) ^ 16) ≤ A * S ^ 16)
    (hε : dmean n m t u (fun H R => by classical
      exact if f.NoPartition r rep H R then 0 else tilt n m t u φ H R) (fun _ => 1) ≤ ε),
    (r : ℝ) * chainTestAvg f c (scalarGaussian r a) + q * (∑ x, φ x * c x) ≤
      C * ((r * cst r (6 * A) + r * (6 * A)) *
        (Rr S h √m + (√m + ((r - 1) * L : ℕ)) * ε)) +
      scoreComparisonError r (2 * (a * ((r : ℝ) / ((r : ℝ) - 1)))) 1
        (tiltVariance r κ ε₀ φ) U₄ (scoreEight m c)
        (designationGap m A κ W φ c) E (tiltShiftError m (n - m) κ β δ φ c) := by
  obtain ⟨C, hC, comp⟩ := gaussian_comp (r := r) (A := A) (hi := hi) hl
  refine ⟨C, hC, ?_⟩
  intro a hal hah n m d K L t u c φ S h ε ε₀ κ β q δ U₄ E U f g h2t rep hrep hrep2 W W0 hwW q1 q2 hU hE hmom hε
  have p1 : dmean n m t u (tilt n m t u φ) (fun _ => 1) ≤ 1 := by
    obtain ⟨ρ, _, h₁, _, law⟩ := row_ratio U.frame g (D := 0) (.inr rfl)
    rw [law (fun _ => 1)]
    simpa only [mul_one, h₁] using (le_refl (1 : ℝ))
  have ha := hl.trans_le hal
  have gcomp := comp hal hah U f hrep hrep2 (tilt_nonneg g) p1 hmom hε
  let k := a * (r / ((r : ℝ) - 1))
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast U.frame.hr
  have k0 : 0 ≤ k := by
    dsimp [k]
    have : (0 : ℝ) < (r : ℝ) - 1 := by linarith
    positivity
  obtain ⟨hd, hbd⟩ := gaussian_deriv_bound k0
  have h := lemma58b U.frame f g h2t U.cen hrep hrep2 (show 0 < A by linarith [U.A1])
    U.cb W0 hwW (fun y => Real.exp (-k * y ^ 2)) (show 0 ≤ 2 * k by positivity)
    hd hbd q1 q2 hU hE
  simp only [pow_two, mul_zero, zero_mul, Real.exp_zero, one_mul] at h
  have h' := (abs_le.mp h).1
  simp only [chainTestAvg, scalarGaussian] at h' ⊢
  dsimp [k] at h' ⊢
  simp only [rowScoreMean, scalarGaussian, pow_two, neg_mul] at gcomp h' ⊢
  linarith

end Last
