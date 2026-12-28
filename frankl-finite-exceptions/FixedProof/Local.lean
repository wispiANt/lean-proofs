module

public import FixedProof.Taylor

@[expose] public section

/-! Local error in compose57 §6, step 19. -/
namespace Curved
noncomputable section
open Real intervalIntegral

private theorem exp_diff {x y : ℝ} (hx : x ≤ 0) :
    exp x - exp y ≤ |x-y| := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add, show x + (y-x) = y by ring] at h
  have k := mul_le_mul_of_nonneg_left (le_abs_self (x-y)) (exp_pos x).le
  have m := mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr hx) (abs_nonneg (x-y))
  linarith

theorem weight_diff {l : ℝ} (hl : 0 ≤ l) (y s : ℝ) :
    |weight l (y+s) - weight l y| ≤ l/2 * |s| * (2*|y|+|s|) := by
  have hn (z : ℝ) : -l * z^2 / 2 ≤ 0 := by
    linarith [mul_nonneg hl (sq_nonneg z)]
  unfold weight
  refine le_trans (b := |-l*(y+s)^2/2 - -l*y^2/2|) (abs_le.mpr ⟨?_, ?_⟩) ?_
  · rw [abs_sub_comm]
    linarith [exp_diff (y := -l*(y+s)^2/2) (hn y)]
  · exact exp_diff (hn _)
  rw [show -l*(y+s)^2/2 - -l*y^2/2 = -(l/2 * s * (2*y+s)) by ring,
    abs_neg, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ l/2 by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa [abs_mul] using abs_add_le (2*y) s

theorem local_taylor {l : ℝ} (hl : 0 ≤ l) (y e : ℝ) :
    primitive l (y+e) - primitive l y - e * weight l y ≤
      l/2 * (2*|y|+|e|) * e^2 := by
  rw [remainder]
  let M := l/2 * |e| * (2*|y|+|e|)
  have hM (s : ℝ) (hs : |s| ≤ |e|) : |weight l (y+s) - weight l y| ≤ M := by
    apply (weight_diff hl y s).trans
    unfold M
    gcongr
  have hf : Continuous (fun s => weight l (y+s) - weight l y) :=
    ((continuous_weight l).comp (continuous_const.add continuous_id)).sub continuous_const
  rcases le_total 0 e with h|h
  · have hh : (∫ s in (0:ℝ)..e, (weight l (y+s) - weight l y)) ≤
        ∫ _ in (0:ℝ)..e, M :=
      integral_mono_on h (hf.intervalIntegrable _ _) intervalIntegrable_const
        (fun s hs => (le_abs_self _).trans (hM s (by
          rw [abs_of_nonneg hs.1, abs_of_nonneg h]; exact hs.2)))
    rw [integral_const, sub_zero, smul_eq_mul] at hh
    unfold M at hh
    rw [abs_of_nonneg h] at hh ⊢
    linarith
  · have hh : (∫ _ in e..(0:ℝ), -M) ≤
        ∫ s in e..(0:ℝ), (weight l (y+s) - weight l y) :=
      integral_mono_on h intervalIntegrable_const (hf.intervalIntegrable _ _)
        (fun s hs => (abs_le.mp (hM s (by
          rw [abs_of_nonpos hs.2, abs_of_nonpos h]; exact neg_le_neg hs.1))).1)
    rw [integral_const, zero_sub, smul_eq_mul] at hh
    unfold M at hh
    rw [integral_symm]
    rw [abs_of_nonpos h] at hh ⊢
    linarith

/-- C is fixed before δ. The multiplier of the R62 moment contains no δ. -/
theorem local_r62 {l C b δ y e : ℝ} (hl : 0 ≤ l) (hc : 0 ≤ C) (hb : 0 ≤ b)
    (hd : 0 ≤ δ) (hd' : 2*δ ≤ 1) (hy : |y| ≤ 2*δ) (he : |e| ≤ 3*b*δ) :
    primitive l (y+e) - primitive l y - e * weight l y ≤
      (l/2 * (4+3*b) * exp (l/2+C)) * δ * (e^2 * weight l y * exp (-C*|y|)) := by
  have h1 := hy.trans hd'
  have h2 : y^2 ≤ 1 := by nlinarith [sq_abs y, abs_nonneg y]
  have hw : 1 ≤ exp (l/2+C) * weight l y * exp (-C*|y|) := by
    unfold weight
    rw [← exp_add, ← exp_add, one_le_exp_iff]
    linarith [mul_le_mul_of_nonneg_left h2 hl, mul_le_mul_of_nonneg_left h1 hc]
  apply (local_taylor hl y e).trans
  calc
    _ ≤ l/2 * ((4+3*b)*δ) * e^2 := by
      gcongr
      linarith
    _ ≤ l/2 * ((4+3*b)*δ) * e^2 * (exp (l/2+C) * weight l y * exp (-C*|y|)) :=
      le_mul_of_one_le_right (by positivity) hw
    _ = _ := by ring
end
end Curved
