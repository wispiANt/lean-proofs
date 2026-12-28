module

public import Mathlib.Tactic
public import Joined.Location.Homogeneous

@[expose] public section

namespace Window.Location

open Filter Finset
open scoped BigOperators Topology

private theorem littleO_of_bigO {f g h : ℕ → ℝ}
    (hfg : LittleO f g) (hgh : BigO g h) : LittleO f h := by
  obtain ⟨C, hC, hCbound⟩ := hgh
  intro ε hε
  filter_upwards [hfg (ε / C) (div_pos hε hC), hCbound] with i h₁ h₂
  calc
    |f i| ≤ (ε / C) * |g i| := h₁
    _ ≤ (ε / C) * (C * |h i|) := mul_le_mul_of_nonneg_left h₂ (div_nonneg hε.le hC.le)
    _ = ε * |h i| := by rw [← mul_assoc, div_mul_cancel₀ _ hC.ne']

private theorem discrepancy_nonneg (s : HomogeneousSequence) (i : ℕ) :
    0 ≤ s.discrepancy i := by
  apply div_nonneg
  · exact sum_nonneg fun X _ => mul_nonneg (abs_nonneg _) (le_min zero_le_one (abs_nonneg _))
  · positivity

private theorem projection_nonneg (s : HomogeneousSequence) (i : ℕ) :
    0 ≤ s.projection i := by
  classical
  unfold HomogeneousSequence.projection
  apply Real.sSup_nonneg
  intro a ha
  obtain ⟨w, _, _, _, rfl⟩ := ha
  positivity

private theorem budget_nonneg (s : HomogeneousSequence) (i : ℕ) :
    0 ≤ s.budget i := by
  exact add_nonneg (by unfold HomogeneousSequence.tau maxAbs; positivity) (projection_nonneg s i)

/-- Use Theorem H on an external error scale, as in the first clip and the
two precision comparisons. The mean need only be bounded from below on that
scale, even if the intrinsic homogeneous budget is smaller. -/
theorem homogeneous_bounds_of_scale (hH : Stmt_H) {ε : ℝ} (hε : 0 < ε)
    (s : HomogeneousSequence) (hs : s.Valid ε) (scale : ℕ → ℝ)
    (hBudget : BigO s.budget scale)
    (hLower : ∃ D : ℝ, 0 < D ∧ ∀ᶠ i in atTop, -(D * |scale i|) ≤ s.mu i) :
    BigO (fun i => |s.mu i| + s.discrepancy i) scale ∧ BigO s.xi scale ∧
      LittleO s.deficit scale ∧ ∀ b : ℝ, 0 < b → LittleO (s.tail b) scale := by
  obtain ⟨c, C, hc, hC, hH⟩ := hH ε hε
  obtain ⟨hUpper, hDeficit, hTail⟩ := hH s hs
  obtain ⟨A, hA, hABound⟩ := hBudget
  obtain ⟨D, hD, hLow⟩ := hLower
  let B := C * A + D + (C * A + D) / c
  have hB : 0 < B := by dsimp [B]; positivity
  have hAbs : ∀ᶠ i in atTop, |s.mu i| + s.discrepancy i ≤ B * |scale i| := by
    filter_upwards [hUpper, hLow, hABound] with i hu hl ha
    have hN := budget_nonneg s i
    have hDisc := discrepancy_nonneg s i
    have hu' : s.mu i + c * s.discrepancy i ≤ (C * A) * |scale i| := by
      rw [abs_of_nonneg hN] at ha
      exact hu.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ha hC.le)
    have hscale := abs_nonneg (scale i)
    have hm : |s.mu i| ≤ (C * A + D) * |scale i| := by
      rw [abs_le]
      constructor <;> nlinarith only [hu', hl, mul_nonneg (mul_nonneg hC.le hA.le) hscale,
        mul_nonneg hD.le hscale, mul_nonneg hc.le hDisc]
    have hd : s.discrepancy i ≤ ((C * A + D) / c) * |scale i| := by
      have hprod : s.discrepancy i * c ≤ (C * A + D) * |scale i| := by
        nlinarith only [hu', hl]
      exact ((le_div_iff₀ hc).2 hprod).trans_eq (by ring)
    simpa [B, add_mul] using add_le_add hm hd
  have hXi : BigO s.xi scale := by
    refine ⟨A + B, by positivity, ?_⟩
    filter_upwards [hAbs, hABound] with i hi ha
    have hN := budget_nonneg s i
    have hXiNonneg : 0 ≤ s.xi i := by
      unfold HomogeneousSequence.xi
      have ht : 0 ≤ s.tau i := by unfold HomogeneousSequence.tau maxAbs; positivity
      linarith [discrepancy_nonneg s i, projection_nonneg s i, abs_nonneg (s.mu i)]
    rw [abs_of_nonneg hXiNonneg, add_mul]
    rw [abs_of_nonneg hN] at ha
    dsimp [HomogeneousSequence.xi, HomogeneousSequence.budget] at ha ⊢
    linarith only [hi, ha]
  refine ⟨⟨B, hB, ?_⟩, hXi, littleO_of_bigO hDeficit hXi,
    fun b hb => littleO_of_bigO (hTail b hb) hXi⟩
  filter_upwards [hAbs] with i hi
  rwa [abs_of_nonneg (add_nonneg (abs_nonneg _) (discrepancy_nonneg s i))]

/-- The corollary stated in §11 follows by taking the intrinsic budget as the
external error scale. -/
theorem homogeneous_corollary (hH : Stmt_H) : Stmt_H' := by
  intro ε hε s hs hLower
  have hBudget : BigO s.budget s.budget := ⟨1, zero_lt_one, by simp⟩
  apply homogeneous_bounds_of_scale hH hε s hs s.budget hBudget
  obtain ⟨D, hD, hLow⟩ := hLower
  refine ⟨D, hD, ?_⟩
  filter_upwards [hLow] with i hi
  rwa [abs_of_nonneg (budget_nonneg s i)]

end Window.Location
