module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic
public import Joined.CompactProfileJets

@[expose] public section

open Filter
open scoped Topology ContDiff

namespace Window.Pairs
noncomputable section

/-- A fixed bump divided by a mass bounded below by one half has jet
bounds in a fixed Gaussian envelope, uniformly over the mass. -/
theorem normalized_bump_jet_bound (b : ℝ → ℝ) (N : ℕ) (hb : ContDiff ℝ N b)
    (R c : ℝ) (hR : 0 ≤ R) (hc : 0 ≤ c) (hs : ∀ t, R < |t| → b t = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 1/2 ≤ q → ∀ i ≤ N, ∀ t,
      ‖iteratedFDeriv ℝ i (fun x => b x/q) t‖ ≤ C * Real.exp (-c*t^2) := by
  obtain ⟨B,hB,hjets⟩ := compact_profile_jet_bound b N hb R 0 hR hs
  refine ⟨2*B*Real.exp (c*R^2), by positivity, ?_⟩
  intro q hq i hi t
  have hq' : 0 < q := by linarith
  have hqi : q⁻¹ ≤ 2 := by rw [← one_div]; exact (div_le_iff₀ hq').2 (by linarith)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  simp only [div_eq_mul_inv, mul_comm _ q⁻¹]
  rw [iteratedDeriv_const_mul _ (hb.of_le (by exact_mod_cast hi)).contDiffAt, abs_mul,
    abs_of_pos (inv_pos.mpr hq')]
  by_cases ht : |t| ≤ R
  · have hd : |iteratedDeriv i b t| ≤ B := by
      simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using hjets i hi t
    have h₂ : t^2 ≤ R^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2
    have h₃ : 1 ≤ Real.exp (c*R^2) * Real.exp (-c*t^2) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith only [mul_le_mul_of_nonneg_left h₂ hc]
    calc
      _ ≤ 2*B := mul_le_mul hqi hd (abs_nonneg _) (by norm_num)
      _ ≤ 2*B*(Real.exp (c*R^2)*Real.exp (-c*t^2)) :=
        le_mul_of_one_le_right (by positivity) h₃
      _ = _ := by ring
  · have ho : IsOpen {s : ℝ | R < |s|} := isOpen_lt continuous_const continuous_abs
    have he : b =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
      filter_upwards [ho.mem_nhds (lt_of_not_ge ht)] with s h using hs s h
    have hd := (he.iteratedFDeriv ℝ i).eq_of_nhds
    have hzero : ‖iteratedFDeriv ℝ i (fun _ : ℝ => (0 : ℝ)) t‖ = 0 := by
      cases i <;> simp [norm_iteratedFDeriv_zero, iteratedFDeriv_const_of_ne]
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, hd, hzero, mul_zero]
    positivity

end
end Window.Pairs
