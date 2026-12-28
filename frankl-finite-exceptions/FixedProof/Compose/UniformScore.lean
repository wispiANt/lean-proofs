module

public import FixedProof.Compose.ScoreComparison

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last

variable {r n t u d m K L : ℕ}

theorem tilt_zero_eq (s : Frame r n t u d m K L) :
    tilt n m t u (fun _ => 0) = fun _ _ => 1 := by
  have hi : t - 1 ≤ (inside n m).card := by
    rw [card_inside s.mln]
    have := s.hm
    omega
  have ho : u + t - 1 ≤ ((inside n m)ᶜ).card := by
    rw [card_outside s.mln]
    have := s.mn
    omega
  have eq (I X : Finset (Fin n)) (D : ℕ) (hD : D ≤ I.card) :
      Greedy.dens I (wt m (fun _ => 0)) D X = 1 := by
    have w : wt m (fun _ : Fin n => (0 : ℝ)) = fun _ => 1 := by ext x; simp [wt]
    rw [w]
    have e : LastTools.es I (fun _ => 1) D = (I.card.choose D : ℝ) := by
      simp [LastTools.es, card_powersetCard]
    rw [Greedy.dens, e, prod_const_one, mul_one]
    exact div_self (by exact_mod_cast (Nat.choose_pos hD).ne')
  funext H R
  unfold tilt
  rw [eq _ _ _ hi, eq _ _ _ ho, mul_one]

theorem Long.uniform_mildly {c : Fin n → ℝ} {A S h : ℝ}
    (U : Long r n t u d m K L c S h A) :
    Mildly r n t u m (fun _ => 0) 1 (A * h) (A * h) := by
  have A0 : 0 ≤ A := by linarith [U.A1]
  have h0 := U.hh
  have k0 : 0 ≤ A * h := mul_nonneg A0 h0
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast U.frame.hr
  have rs : 0 < 16 * (r : ℝ) ^ 2 := by positivity
  have sm := (le_div_iff₀ rs).mp U.small
  have sk : 6 * (A * h) * (16 * (r : ℝ) ^ 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show 6 * (A * h) ≤ 6 * A * (h + 1 / m) by
      nlinarith [show 0 ≤ A * (1 / (m : ℝ)) by positivity]) rs.le).trans sm
  have se : 20 * r * (A * h) ≤ 1 := by
    have e : 20 * (r : ℝ) ≤ 6 * (16 * (r : ℝ) ^ 2) := by nlinarith [sq_nonneg ((r : ℝ) - 1)]
    calc
      _ ≤ (6 * (16 * (r : ℝ) ^ 2)) * (A * h) := mul_le_mul_of_nonneg_right e k0
      _ ≤ 1 := by linarith
  refine ⟨by norm_num, le_rfl, by simp, by simp, ?_, ?_, k0, ?_, se, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast (Nat.sub_le t 1)) U.ht
  · refine le_trans ?_ U.hu
    exact_mod_cast (show u + t - 1 ≤ t + u by omega)
  · simp [normSq]
  · simpa [normSq] using (mul_nonneg k0 (Real.sqrt_nonneg (m : ℝ)))
  · simpa [normSq] using (mul_nonneg k0 (Real.sqrt_nonneg ((n - m : ℕ) : ℝ)))


/-- The uniform case of the score comparison. With zero tilt the score
residual has no likelihood-ratio cost. -/
theorem uniform_score_compare {c : Fin n → ℝ} {A S h : ℝ} (U : Long r n t u d m K L c S h A)
    (f : Test n m d K ((r - 1) * L) L) (h2t : 2 ≤ t)
    {rep : Finset ℕ} (hrep : rep ⊆ range r) (hrep2 : rep.card = 2)
    (p : ℝ → ℝ) {C U₄ : ℝ} (hC : 0 ≤ C) (hp : Differentiable ℝ p)
    (hpd : ∀ x, |deriv p x| ≤ C * |x|)
    (hU : avg n m (fun σ => (f.cut σ : ℝ) ^ 4) ≤ U₄) :
    |(∑ i ∈ range r, dmean n m t u (fun _ _ => 1) (fun σ =>
      (f.rowCut (repN t u rep i) σ : ℝ) *
        p (freeY m c (σ • holes n m t) (σ • reps n (u + t - 1))
          (σ • rowPos n m d (repN t u rep i) K)))) -
      (r : ℝ) * chainTestAvg f c p| ≤
        (r : ℝ) * (√√U₄ * √(C ^ 2 * (2 * designationGap m A (A * h) 1 (fun _ => 0) c +
          8 * (√√(scoreEight m c) * √(designationGap m A (A * h) 1 (fun _ => 0) c))))) := by
  let δ := max |((t - 1 : ℕ) : ℝ) / m| |((u + t - 1 : ℕ) : ℝ) / (n - m : ℕ)|
  have q1 : |((t - 1 : ℕ) : ℝ) / m - 0| ≤ δ := by simpa only [sub_zero] using le_max_left _ _
  have q2 : |((u + t - 1 : ℕ) : ℝ) / (n - m : ℕ) - 0| ≤ δ :=
    by simpa only [sub_zero] using le_max_right _ _
  have H := lemma58b U.frame f U.uniform_mildly h2t U.cen hrep hrep2 (by linarith [U.A1])
    U.cb (W := 1) (by norm_num) (by simp [wt]) p hC hp hpd q1 q2 hU (E := _) le_rfl
  have nz : normSq (fun _ : Fin n => (0 : ℝ)) = 0 := by simp [normSq]
  simpa only [tilt_zero_eq U.frame, scoreComparisonError, tiltVariance, tiltShiftError, nz,
    Nat.cast_ofNat, Real.sqrt_zero, Real.sqrt_one, mul_zero, zero_mul, add_zero, sub_zero, mul_one, one_mul] using H

end Last
