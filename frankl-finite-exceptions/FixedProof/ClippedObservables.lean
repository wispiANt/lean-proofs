module

public import FixedProof.Compose.TiltMoments
public import FixedProof.RowResidualBudget
public import FixedProof.ChainScoreMoments

@[expose] public section

open Finset Last
open scoped Pointwise

namespace Nonlinear

variable {n m d K L r t u : ℕ}

/-- Both row marginal laws act on functions of the cutoff and the true
rank-zero score. These two variables use the same functions of the
observed clip in the uniform and designated chains. -/
theorem cutoff_score_observable (s : Frame r n t u d m K L)
    (f : Test n m d K ((r - 1) * L) L) (D : ℕ) :
    ∃ T : (Clip r L → Finset (Fin n)) → ℝ,
      (∀ σ, T (chainSets n m d K L r σ) = f.cut σ) ∧
      (∀ σ, T (rowSets n m d K L r D σ) = f.rowCut D σ) ∧
      ∀ c : Fin n → ℝ, ∃ Z : (Clip r L → Finset (Fin n)) → ℝ,
        (∀ σ, Z (chainSets n m d K L r σ) = lin c (chain m d σ K)) ∧
        (∀ σ, Z (rowSets n m d K L r D σ) = lin c (σ • rowPos n m d D K)) := by
  obtain ⟨T, ch, ro⟩ := f.cut_fun
  have hlo := s.hL
  have hB : 1 ≤ (r - 1) * L := hlo.trans s.LB
  let zero : Clip r L := ⟨0, by rw [mem_Ioc]; omega⟩
  refine ⟨T, fun σ => (ch σ).symm, fun σ => (ro D σ).symm, ?_⟩
  intro c
  refine ⟨fun V => lin c (V zero), ?_, ?_⟩
  · intro σ
    change lin c (chain m d σ (rank K 0)) = _
    simp [rank]
  · intro σ
    change lin c (σ • rowPos n m d D (rank K 0)) = _
    simp [rank]

/-- The residual fourth moment at the true central score follows from
the fourth moment of the clipped cutoff and the energy of the score. -/
theorem cutoff_score_residual_fourth (f : Test n m d K ((r - 1) * L) L)
    {c : Fin n → ℝ} (hc : Centred m c) (hm : 0 < m) {S U V : ℝ}
    (hU : avg n m (fun σ => (f.cut σ : ℝ) ^ 4) ≤ U * S ^ 4)
    (hV : √(normSq c) ≤ V * S) :
    avg n m (fun σ => ((f.cut σ : ℝ) / √m - lin c (chain m d σ K) / √m) ^ 4) ≤
      16 * (U + 64 * LastTools.momC 4 * V ^ 4) * (S / √(m : ℝ)) ^ 4 := by
  have power (x : ℝ) : |x| ^ 4 = x ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  have hT : avg n m (fun σ => |(f.cut σ : ℝ)| ^ 4) ≤ U * S ^ 4 := by
    simpa only [power] using hU
  have score := chain_score_moment (d := d) hc K 4 (by decide)
  have sBound : avg n m (fun σ => |lin c (chain m d σ K)| ^ 4) ≤
      (64 * LastTools.momC 4 * V ^ 4) * S ^ 4 := by
    refine score.trans ?_
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hV 4
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 64 * LastTools.momC 4 by
      exact mul_nonneg (by norm_num) (LastTools.momC_pos 4).le)
    norm_num at h' ⊢
    convert h' using 1 <;> ring
  have h := row_residual_moment (fun σ => (f.cut σ : ℝ))
    (fun σ => lin c (chain m d σ K)) 4 (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)) hT sBound
  simpa only [power, show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num] using h

/-- Under the tilt, Cauchy–Schwarz with the row likelihood turns the
uniform residual fourth moment into the recentering residual bound. -/
theorem tilted_residual_second {c φ : Fin n → ℝ} {ε₀ κ β : ℝ}
    (s : Frame r n t u d m K L) (g : Mildly r n t u m φ ε₀ κ β)
    (f : Test n m d K ((r - 1) * L) L) {D : ℕ} (hD : D = u + t - 1 ∨ D = 0)
    {M : ℝ} (hM : avg n m (fun σ =>
      ((f.cut σ : ℝ) / √m - lin c (chain m d σ K) / √m) ^ 4) ≤ M) :
    dmean n m t u (tilt n m t u φ)
      (fun σ => ((f.rowCut D σ : ℝ) / √m - lin c (σ • rowPos n m d D K) / √m) ^ 2) ≤
      √(1 + tiltVariance r κ ε₀ φ) * √M := by
  obtain ⟨T, chT, roT, hZ⟩ := cutoff_score_observable s f D
  obtain ⟨Z, chZ, roZ⟩ := hZ c
  have h := tilted_moment s g hD (fun V => (T V / √m - Z V / √m) ^ 2) (E := M)
  simp only [chT, roT, chZ, roZ, ← pow_mul] at h
  exact h hM

end Nonlinear
