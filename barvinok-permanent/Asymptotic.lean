module

public import Reduction
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Stirling

@[expose] public section

noncomputable section
namespace Barvinok
open Real Stirling Filter
open scoped Topology

def B (s : ℝ) := 1 + log s + s * log (Gamma (1 + s⁻¹))

theorem B_inv_nat {k : ℕ} :
    B (k : ℝ)⁻¹ = 1 - log k + log (Nat.factorial k) / k := by
  rw [B, inv_inv, log_inv, add_comm (1 : ℝ) (k : ℝ), Gamma_nat_eq_factorial]
  ring

private theorem correction_mono :
    Monotone (fun n : ℕ => log (stirlingSeq (n+1)) - 1 / (12 * (n+1 : ℝ))) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := log_stirlingSeq_sdiff_le (n+1)
  have e : (1:ℝ) / (12 * (n+1)) - 1 / (12 * (↑(n+1 : ℕ)+1)) =
      1 / (12 * ↑(n+1 : ℕ) * (↑(n+1 : ℕ)+1)) := by
    push_cast
    field_simp
    ring
  linarith [h.trans_eq e.symm]

theorem log_factorial_upper {m : ℕ} (hm : 0 < m) :
    log (Nat.factorial m) ≤ m * log m - m + log (2 * π * m) / 2 + 1/(12*m) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have h0 : Tendsto (fun n : ℕ => (1:ℝ) / (12 * (n+1))) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact Tendsto.const_mul_atTop (by norm_num) (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h1 := (tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)).log
    (by positivity : √π ≠ 0)
  have h := correction_mono.ge_of_tendsto (b := n) (h1.sub h0)
  simp only [sub_zero, log_stirlingSeq_formula] at h
  rw [log_sqrt pi_pos.le, log_div (by positivity) (by positivity), log_exp] at h
  rw [show (2:ℝ)*π*↑(n+1 : ℕ) = 2*↑(n+1 : ℕ)*π by ring,
    log_mul (by positivity) pi_pos.ne']
  push_cast at *
  linarith

end Barvinok

namespace Barvinok
open Real

theorem gamma_chord {x : ℝ} {m : ℕ} (hm : (m : ℝ) ≤ x) (hx : x ≤ m+1) :
    log (Gamma (1+x)) ≤ log (Nat.factorial m) + (x-m) * log (m+1) := by
  have h := convexOn_log_Gamma.2
    (show (m:ℝ)+1 ∈ Set.Ioi (0:ℝ) from by exact Set.mem_Ioi.mpr (by positivity))
    (show (m:ℝ)+1+1 ∈ Set.Ioi (0:ℝ) from by exact Set.mem_Ioi.mpr (by positivity))
    (sub_nonneg.mpr hx) (sub_nonneg.mpr hm) (by ring)
  simp only [Function.comp_apply, smul_eq_mul] at h
  rw [show (m + 1 - x) * (m + 1) + (x - m) * (m + 1 + 1) = 1 + x by ring,
    Gamma_add_one (by positivity : (m : ℝ)+1 ≠ 0), Gamma_nat_eq_factorial,
    log_mul (by positivity) (by positivity)] at h
  linarith

theorem log_gamma_upper {x : ℝ} (hx : 2 ≤ x) :
    log (Gamma (1+x)) ≤ x * log x - x + log (2*π*x)/2 + 3/x := by
  let m := ⌊x⌋₊
  have hm : (m:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx' : x < (m:ℝ)+1 := Nat.lt_floor_add_one x
  have hm' : (1 : ℝ) ≤ m := by linarith
  have mp : 0 < (m:ℝ) := by linarith
  have mp' : 0 < m := by exact_mod_cast mp
  have xp : 0 < x := by linarith
  have hconv : m * log m + (x-m) * (log m + 1) ≤ x * log x := by
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos mp xp)) xp.le
    rw [log_div mp.ne' xp.ne', mul_sub x (m / x), mul_div_cancel₀ _ xp.ne'] at h
    linarith
  have hl := log_le_sub_one_of_pos (div_pos (by positivity : (0:ℝ) < m+1) mp)
  rw [log_div (by positivity) mp.ne', show ((m:ℝ)+1)/m - 1 = 1/m by field_simp; ring] at hl
  have he := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hm)
  have he' := mul_le_mul_of_nonneg_right (show x-m ≤ 1 by linarith) (by positivity : (0:ℝ) ≤ 1/m)
  have hc : 1/(12*(m:ℝ)) + 1/m ≤ 3/x := by
    field_simp
    linarith
  have hp := log_le_log (by positivity : 0 < 2*π*m)
    (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*π))
  linarith [gamma_chord hm hx'.le, log_factorial_upper mp']
end Barvinok

namespace Barvinok
open Real

theorem exponent_upper {N γ : ℝ} (hg : 0 < γ) (hn : 2*γ ≤ N) :
    N * (B (γ/N) - 1) ≤ -N + log (2*π*N/γ) * (γ/2) + 3*γ^2/N := by
  have np : 0 < N := by linarith
  have hx : 2 ≤ N/γ := (le_div_iff₀ hg).mpr hn
  have h := mul_le_mul_of_nonneg_left (log_gamma_upper hx) hg.le
  rw [B, inv_div, log_div hg.ne' np.ne']
  rw [log_div np.ne' hg.ne', ← mul_div_assoc] at h
  convert add_le_add_left h (N * (log γ - log N)) using 1
  · field_simp
    ring
  · field_simp
    ring

theorem explicit_asymptotic {N γ : ℝ} (hg : 1 ≤ γ) (hn : 6*γ^2 ≤ N) :
    exp (N * (B (γ/N) - 1)) ≤
      exp (-N) * (2*π*N/γ)^(γ/2) * (1 + 6*γ^2/N) := by
  have gp : 0 < γ := by linarith
  have np : 0 < N := by nlinarith
  have h := exp_le_exp.mpr (exponent_upper gp (by nlinarith : 2*γ ≤ N))
  have hu : 3*γ^2/N ≤ 1/2 := by rw [div_le_iff₀ np]; linarith
  have hl : 0 ≤ 3*γ^2/N := by positivity
  have he := exp_bound_div_one_sub_of_interval hl (by linarith)
  have he' : 1 / (1 - 3*γ^2/N) ≤ 1 + 6*γ^2/N := by
    rw [show 6*γ^2/N = 2 * (3*γ^2/N) by ring, div_le_iff₀ (by linarith : 0 < 1 - 3*γ^2/N)]
    nlinarith
  rw [exp_add, exp_add] at h
  rw [rpow_def_of_pos (by positivity)]
  exact h.trans (mul_le_mul_of_nonneg_left (he.trans he') (by positivity))
end Barvinok
