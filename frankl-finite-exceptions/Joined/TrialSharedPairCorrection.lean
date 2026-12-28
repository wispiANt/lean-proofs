module

public import Joined.TrialScoreCorrection

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace Window.Pairs

/-- Averaging over the other part of a row pair retains both product
norms in the first-order shared-label correction. The two tests can
depend on their corresponding row in the other part. -/
theorem trial_shared_pair_score_correction {α Ω : Type*} [DecidableEq α]
    (other : Finset Ω) (M : Finset α) (a k : ℕ) (hk : 0 < k) (hroom : a + 2 * k ≤ M.card)
    (f g : Ω → Finset α → ℝ) (c : α → ℝ) (P L R E : ℝ)
    (hP : 0 < P) (hL : 0 ≤ L) (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hc : ∀ x ∈ M, |c x| ≤ L)
    (hf : (𝔼 w ∈ other, smean M (a+1) (fun X => f w X ^ 2)) ≤ R ^ 2)
    (hg : (𝔼 w ∈ other, smean M k (fun Y => g w Y ^ 2)) ≤ E ^ 2) :
    |𝔼 w ∈ other, smean M (a+1) (fun X => 𝔼 x ∈ X, (f w X * (c x / P)) *
      (smean (M \ X) (k-1) (fun Y => g w (insert x Y)) -
        smean (M \ X) k (g w)))| ≤
      R * E * (L / P * (2 / Real.sqrt k)) := by
  let F (w : Ω) := Real.sqrt (smean M (a+1) (fun X => f w X ^ 2))
  let G (w : Ω) := Real.sqrt (smean M k (fun Y => g w Y ^ 2))
  let term (w : Ω) := smean M (a+1) (fun X => 𝔼 x ∈ X, (f w X * (c x / P)) *
      (smean (M \ X) (k-1) (fun Y => g w (insert x Y)) -
        smean (M \ X) k (g w)))
  let K : ℝ := L / P * (2 / Real.sqrt k)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hF (w : Ω) : F w ^ 2 = smean M (a+1) (fun X => f w X ^ 2) :=
    Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)
  have hG (w : Ω) : G w ^ 2 = smean M k (fun Y => g w Y ^ 2) :=
    Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)
  have hnorm : (𝔼 w ∈ other, F w * G w) ≤ R * E := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg hR hE)
    rw [mul_pow]
    have h := expect_mul_sq_le_sq_mul_sq other F G
    simp only [hF, hG] at h
    exact h.trans (mul_le_mul hf hg (expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  change |𝔼 w ∈ other, term w| ≤ R * E * K
  calc
    _ ≤ 𝔼 w ∈ other, |term w| := abs_expect_le _ _
    _ ≤ 𝔼 w ∈ other, K * (F w * G w) := by
      refine expect_le_expect fun w _ => (trial_shared_label_score_correction M a k hk hroom
        (f w) (g w) c P L (F w) (G w) hP hL (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hc
        (hF w).symm.le (hG w).symm.le).trans_eq ?_
      dsimp only [K]
      ring
    _ = K * (𝔼 w ∈ other, F w * G w) := (mul_expect _ _ _).symm
    _ ≤ K * (R * E) := mul_le_mul_of_nonneg_left hnorm hK
    _ = _ := mul_comm _ _

end Window.Pairs
