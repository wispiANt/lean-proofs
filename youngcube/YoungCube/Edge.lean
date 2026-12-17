module
public import YoungCube.Defs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

public section
noncomputable section
open Real Set Filter Topology
open scoped ENNReal
namespace YoungCube

private theorem edge_gap {s : ℝ} (hs : 1 < s) :
    ∃ x : ℝ, 0 < x ∧ (1+x^s)^(2/s) < 1+x+x^2 := by
  have hs0 : s ≠ 0 := by linarith
  let f := fun x : ℝ => 1+x+x^2 - (1+x^s)^(2/s)
  have hd : HasDerivAt f 1 0 := by
    have A := hasDerivAt_id' (0 : ℝ)
    have C : HasDerivAt (fun x : ℝ => x^s) 0 0 := by
      simpa [zero_rpow (sub_ne_zero.mpr hs.ne')] using A.rpow_const (Or.inr hs.le)
    have E := (C.const_add 1).rpow_const (p := 2/s) (Or.inl (by simp [zero_rpow hs0]))
    simpa [f, Pi.sub_def, Pi.add_def] using ((A.const_add 1).add (A.pow 2)).sub E
  have hev := hd.tendsto_slope_zero_right.eventually (lt_mem_nhds zero_lt_one)
  have hp : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ 0 < x⁻¹ • (f (0+x)-f 0) := by
    filter_upwards [self_mem_nhdsWithin, hev] with x hx hfx using ⟨hx, hfx⟩
  obtain ⟨x, hx, hfx⟩ := hp.exists
  rw [zero_add, show f 0 = 0 by simp [f, zero_rpow hs0], sub_zero, smul_eq_mul] at hfx
  exact ⟨x, hx, sub_pos.mp (pos_of_mul_pos_right hfx (by positivity))⟩

theorem edge {q : ℝ≥0∞} (hq : 1 ≤ q) (hq2 : q ≤ 2) (h : Scalar 2 q 1) : q = 1 := by
  by_contra hne
  have hfin : q ≠ ⊤ := (hq2.trans_lt (by simp)).ne
  have hs : 1 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal (by simp) hfin).mpr (lt_of_le_of_ne hq (Ne.symm hne))
  obtain ⟨x, hx, hg⟩ := edge_gap hs
  have hh := h 1 1 1 x zero_le_one zero_le_one zero_le_one hx.le
  norm_num [outSq, pairSq, hfin] at hh
  linarith

end YoungCube
