module

public import FixedProof.Compose.L59
public import FixedProof.Proposition64Interfaces
public import FixedProof.CompositionRangeThree
public import FixedProof.CutScales

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

set_option maxHeartbeats 850000 in
/-- The actual Corollary 59 at the narrower Gaussian weight, with its
explicit finite error. This form uses the density q = r h. -/
theorem corollary59_phi_two_at_cut {r : ℕ} {A : ℝ} (hr : 3 ≤ r) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {n m d K L t u : ℕ} {h η S ε ε₀ κ β U₄ E W : ℝ}
    {F : Finset (Finset (Fin n))} {c φ : Fin n → ℝ}
    (cut : Cut r n t u d m K h η F)
    (U : Long r n t u d m K L c S h A) (f : Test n m d K ((r - 1) * L) L)
    (g : Mildly r n t u m φ ε₀ κ β) (h2t : 2 ≤ t)
    {rep : Finset ℕ} (repS : rep ⊆ range r) (rep2 : rep.card = 2)
    (W0 : 0 ≤ W) (wW : ∀ x, wt m φ x ≤ W)
    (hU : avg n m (fun σ => (f.cut σ : ℝ) ^ 4) ≤ U₄)
    (hE : avg n m (fun σ => ((f.cut σ : ℝ) - lin c (chain m d σ K)) ^ 2) ≤ E)
    (mom : ∀ i < r, dmean n m t u (tilt n m t u φ)
      (fun σ => (f.rowCut (repN t u rep i) σ : ℝ) ^ 16) ≤ A * S ^ 16)
    (exc : dmean n m t u (fun H R => if f.NoPartition r rep H R then 0 else tilt n m t u φ H R)
      (fun _ => 1) ≤ ε),
      let δ := η * (r * h) + 1 / (m : ℝ) + 1 / (n - m : ℕ)
      let p := (curvedCutMeans cut f c).2
      (r : ℝ) * (p + h * ∑ x, φ x * c x) ≤
        C * ((r * Comp.cst r (6 * A) + r * (6 * A)) *
          (Comp.Rr S h √m + (√m + ((r - 1) * L : ℕ)) * ε)) +
        scoreComparisonError r (4 * lam r n m) 1 (tiltVariance r κ ε₀ φ) U₄ (scoreEight m c)
          (designationGap m A κ W φ c) E (tiltShiftError m (n - m) κ β δ φ c) := by
  obtain ⟨C, C0, upper⟩ := corollary59 (r := r) (A := A) (lo := 1) (hi := 12 * r) one_pos
  refine ⟨C, C0, ?_⟩
  intro n m d K L t u h η S ε ε₀ κ β U₄ E W F c φ cut U f g h2t rep repS rep2 W0 wW hU hE mom exc δ p
  have r0 : (0 : ℝ) < r := by linarith only [cut.r3]
  have br : (0 : ℝ) < r - 1 := by linarith only [cut.r3]
  let a := 2 * lam r n m * (((r : ℝ) - 1) / r)
  have al : 1 ≤ a := by
    dsimp [a]
    have b := mul_le_mul_of_nonneg_right cut.lam_ge (by positivity : 0 ≤ 2 * (((r : ℝ) - 1) / r))
    have eq : (r : ℝ) * (2 * (((r : ℝ) - 1) / r)) = 2 * ((r : ℝ) - 1) := by field_simp
    rw [eq] at b
    nlinarith only [b, cut.r3]
  have ah : a ≤ 12 * (r : ℝ) := by
    have b : (((r : ℝ) - 1) / r) ≤ 1 := (div_le_one r0).mpr (by linarith)
    dsimp [a]
    nlinarith only [mul_le_of_le_one_right (show 0 ≤ 2 * lam r n m by have := cut.lam_pos; positivity) b,
      cut.lam_le]
  obtain ⟨q1, q2⟩ := tilt_densities_of_cut cut
  have result := upper al ah U f g h2t repS rep2 W0 wW q1 q2 hU hE mom exc
  have rate : a * ((r : ℝ) / ((r : ℝ) - 1)) = 2 * lam r n m := by dsimp [a]; field_simp
  have arg : scalarGaussian r a = fun y => Real.exp (-2 * lam r n m * y ^ 2) := by
    funext y
    unfold scalarGaussian
    rw [neg_mul, rate]
    congr 1
    ring
  rw [arg, rate] at result
  have e : (r : ℝ) * p + (r : ℝ) * h * (∑ x, φ x * c x) = r * (p + h * (∑ x, φ x * c x)) := by ring
  change (r : ℝ) * p + ((r : ℝ) * h) * (∑ x, φ x * c x) ≤ _ at result
  rw [e] at result
  simpa only [show 2 * (2 * lam r n m) = 4 * lam r n m by ring] using result

end Last
