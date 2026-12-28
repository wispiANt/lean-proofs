module

public import FixedProof.ClippedObservables
public import FixedProof.ClippedTaylor

@[expose] public section

namespace Nonlinear

open Last

noncomputable def clippedWeightMoment {n m d K B L : ℕ} (f : Test n m d K B L)
    (c : Fin n → ℝ) (rate C₁ : ℝ) : ℝ :=
  let P : ℝ := √(m : ℝ)
  P * avg n m (fun σ =>
    let y := lin c (chain m d σ K) / P
    Curved.moment rate C₁ y ((f.cut σ : ℝ) / P - y))

noncomputable def clippedResidualTail {n m d K B L : ℕ} (f : Test n m d K B L)
    (c : Fin n → ℝ) (band : ℝ) : ℝ := by
  classical
  exact avg n m (fun σ =>
    if |(f.cut σ : ℝ) / √m - lin c (chain m d σ K) / √m| ≤ band then 0 else 1)

noncomputable def clippedCurvedMean {n m d K B L : ℕ} (f : Test n m d K B L)
    (rate : ℝ) : ℝ :=
  √(m : ℝ) * avg n m (fun σ => Sc.psi rate ((f.cut σ : ℝ) / √m))

noncomputable def clippedPhiTwoMean {n m d K B L : ℕ} (f : Test n m d K B L)
    (c : Fin n → ℝ) (rate : ℝ) : ℝ :=
  avg n m (fun σ => (f.cut σ : ℝ) *
    Real.exp (-2 * rate * (lin c (chain m d σ K) / √(m : ℝ)) ^ (2 : ℕ)))

/-- Moment data for the cutoff. The error on its approximation to the
central score is kept separate from its uniform moments. -/
structure ClippedMomentData {n m d K r L : ℕ} (f : Test n m d K ((r - 1) * L) L)
    (c : Fin n → ℝ) (S M₄ M₆ V E : ℝ) : Prop where
  fourth_nonnegative : 0 ≤ M₄
  sixth_nonnegative : 0 ≤ M₆
  energy_nonnegative : 0 ≤ V
  fourth : avg n m (fun σ => (f.cut σ : ℝ) ^ 4) ≤ M₄ * S ^ 4
  sixth : avg n m (fun σ => |(f.cut σ : ℝ)| ^ 6) ≤ M₆ * S ^ 6
  energy : √(normSq c) ≤ V * S
  approximation : avg n m (fun σ => ((f.cut σ : ℝ) - lin c (chain m d σ K)) ^ 2) ≤ E

/-- Constants in the score bounds depend only on the specified energy
bound, and hence precede the choice of the family. -/
noncomputable def scoreMoment (V : ℝ) (k : ℕ) : ℝ :=
  (2 : ℝ) ^ k * (4 * LastTools.momC k) * V ^ k

theorem scoreMoment_nonneg {V : ℝ} (hV : 0 ≤ V) (k : ℕ) : 0 ≤ scoreMoment V k := by
  have := (LastTools.momC_pos (k : ℝ)).le
  unfold scoreMoment
  positivity

theorem clipped_score_moment {n m d K : ℕ} {c : Fin n → ℝ} (hc : Centred m c)
    {V S : ℝ} (hV : √(normSq c) ≤ V * S) (k : ℕ) (hk : 2 ≤ k) :
    avg n m (fun σ => |lin c (chain m d σ K)| ^ k) ≤ scoreMoment V k * S ^ k := by
  refine (chain_score_moment hc K k hk).trans ?_
  unfold scoreMoment
  have hC := (LastTools.momC_pos (k : ℝ)).le
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hV k)
    (show 0 ≤ (2 : ℝ) ^ k * (4 * LastTools.momC k) by positivity)).trans_eq (by
      rw [mul_pow]
      ring)

theorem clipped_normalized_score_moment {n m d K : ℕ} {c : Fin n → ℝ} (hc : Centred m c)
    {V S : ℝ} (hV : √(normSq c) ≤ V * S) (hm : 0 < m) (k : ℕ) (hk : 2 ≤ k) :
    avg n m (fun σ => |lin c (chain m d σ K) / √m| ^ k) ≤
      scoreMoment V k * (S / √(m : ℝ)) ^ k := by
  have P0 : 0 < √(m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  simp_rw [abs_div, abs_of_pos P0, div_pow, div_eq_inv_mul, avg_mul]
  exact (mul_le_mul_of_nonneg_left (clipped_score_moment hc hV k hk) (by positivity)).trans_eq
    (by ring)

end Nonlinear
