module

public import FixedProof.ActualScoreReplace
public import FixedProof.ComposePin
public import FixedProof.ClippedObservables
public import FixedProof.LinearReading

@[expose] public section

open Finset Last
open scoped Pointwise

namespace Nonlinear

variable {n m d K L r t u : ℕ}

theorem signs_dmean_eq (g : Finset (Fin n) → Finset (Fin n) → ℝ)
    (F : Equiv.Perm (Fin n) → ℝ) : Signs.dmean n m t u g F = dmean n m t u g F := rfl

theorem signs_freeY_eq (c : Fin n → ℝ) (H R X : Finset (Fin n)) :
    Signs.freeY m c H R X = freeY m c H R X := rfl

theorem signs_rowPos_eq (D : ℕ) : Signs.rowPos n m d D K = rowPos n m d D K := rfl

theorem signs_holes_eq : Signs.holes n m t = holes n m t := rfl

theorem signs_reps_eq (D : ℕ) : Signs.reps n D = reps n D := rfl

/-- The linear part of the comparison under a prescribed label, before
the mean score shift is evaluated. -/
theorem prescribed_linear_reading (s : Frame r n t u d m K L)
    (f : Test n m d K ((r - 1) * L) L) (ht : 2 ≤ t)
    (p : Signs.Prescription) {G : Finset (Fin n)} (hG : G ⊆ p.side n m) (hnG : G.Nonempty)
    {D : ℕ} (hD : D = u + t - 1 ∨ D = 0)
    {c : Fin n → ℝ} (hc : Centred m c) {A V lam κ U J₄ J₈ E : ℝ}
    (hA : 0 ≤ A) (hcb : ∀ x, |c x| ≤ A) (hlam : 0 ≤ lam) (hκ : 0 ≤ κ)
    (Vi : ((t - 1 : ℕ) : ℝ) / m * normSq c ≤ V)
    (Vo : ((u + t - 1 : ℕ) : ℝ) / ((n - m : ℕ) : ℝ) * normSq c ≤ V)
    (hU : avg n m (fun σ => (f.cut σ : ℝ) ^ 4) ≤ U)
    (hJ₄ : avg n m (fun σ => (lin c (chain m d σ K) / √m) ^ 4) ≤ J₄)
    (hJ₈ : avg n m (fun σ => (lin c (chain m d σ K) / √m) ^ 8) ≤ J₈)
    (hE : avg n m (fun σ => ((f.cut σ : ℝ) - lin c (chain m d σ K)) ^ 2) ≤ E) :
    let C := (1 + 4 * κ) * lam
    let W := 16 * Signs.fourthEnvelope A V / (m : ℝ) ^ 2
    |dmean n m t u (Signs.pin p m G) (fun σ => (f.rowCut D σ : ℝ) *
      linearReading lam κ (freeY m c (σ • holes n m t) (σ • reps n (u + t - 1))
        (σ • rowPos n m d D K))) - chainTestAvg f c (linearReading lam κ) -
      (1 - κ) * dmean n m t u (Signs.pin p m G) (fun σ => lin c (σ • rowPos n m d D K))| ≤
      √(5 * (r : ℝ) * √U) * √(C ^ 2 * (2 * W + 8 * (√(5 * (r : ℝ) * J₄) * √W))) +
        √(5 * (r : ℝ) / G.card) * √(2 * (1 - κ) ^ 2 * E + 2 * C ^ 2 * (√U * √J₈)) := by
  intro C W
  let a := linearReading lam κ
  have ha : a 0 = 1 - κ := by simp [a, linearReading, Curved.weight]
  obtain ⟨diff, deriv⟩ := linear_reading_derivative hlam hκ
  have C0 : 0 ≤ C := by dsimp [C]; positivity
  have step := score_test_step C0 diff deriv
  have quad (x : ℝ) : |a x - a 0| ≤ C * x ^ 2 := by
    simpa only [sub_zero, abs_zero, mul_zero, add_zero, mul_assoc, ← sq, sq_abs] using step x 0
  obtain ⟨T, chT, roT, _⟩ := cutoff_score_observable s f D
  have hT : avg n m (fun σ => T (chainSets n m d K L r σ) ^ 2) ≤ √U := by
    rw [← Real.sqrt_sq (avg_nonneg (fun σ _ => sq_nonneg (T (chainSets n m d K L r σ))))]
    apply Real.sqrt_le_sqrt
    refine (avg_sq_le _).trans ?_
    simpa only [chT, ← pow_mul] using hU
  have residual := test_residual (fun σ => T (chainSets n m d K L r σ))
    (fun σ => lin c (chain m d σ K)) a quad
    (by simpa only [chT] using hU) hJ₈ (by simpa only [chT] using hE)
  have compare := Signs.prescribed_rank_zero_replacement p (Signs.frameOf s) ht hD hG hnG
    hc hA hcb Vi Vo T a C0 step hT hJ₄ residual
  have zero : avg n m (fun σ => lin c (chain m d σ K)) = 0 := by
    have a := avg_lin (n := n) (m := m) (.inl rfl) (A := start n m d K ∩ inside n m)
      inter_subset_right (c := c) hc.1
    have b := avg_lin (n := n) (m := m) (.inr rfl) (A := start n m d K \ inside n m)
      (fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2) (c := c) hc.2
    have eq : avg n m (fun σ => lin c (chain m d σ K)) =
        avg n m (fun σ => lin c (σ • (start n m d K ∩ inside n m))) +
        avg n m (fun σ => lin c (σ • (start n m d K \ inside n m))) := by
      rw [← avg_add]
      exact avg_congr fun σ _ => by rw [chain_eq]; exact lin_split c σ _
    rw [eq, a, b, add_zero]
  have chT' (σ : Equiv.Perm (Fin n)) : T (Signs.chainSets n m d K L r σ) = f.cut σ := chT σ
  have roT' (σ : Equiv.Perm (Fin n)) : T (Signs.rowSets n m d K L r D σ) = f.rowCut D σ := roT σ
  simpa only [W, chT', roT', ha, zero, sub_zero, a, chainTestAvg, signs_dmean_eq,
    signs_freeY_eq, signs_rowPos_eq, signs_holes_eq, signs_reps_eq] using compare

end Nonlinear
