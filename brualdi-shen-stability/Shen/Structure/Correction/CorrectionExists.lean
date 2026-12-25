module

public import Shen.Structure.Correction.Finish
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace BrualdiShen.Crossing
open Parameters Separation

/-- The numerical conditions of the correction. -/
theorem correction_scale {γ : ℝ} {d k D : ℕ} (hγ : 0 < γ) (h1 : 10^20 ≤ d) (h4 : γ⁻¹ ≤ d)
    (hk : d^100 ≤ k) (kD : k ≤ D) :
    1/(d:ℝ)^25 ≤ γ/16 ∧ 409600 < γ^2 * (k:ℝ)^2 ∧ 32 / delta γ ≤ D := by
  have d0 : 0 < d := by omega
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast d0
  have big : (10:ℝ)^20 ≤ d := by exact_mod_cast h1
  have hi : 1 ≤ γ * d := by
    have := mul_le_mul_of_nonneg_left h4 hγ.le
    rwa [mul_inv_cancel₀ hγ.ne'] at this
  have hkr : (d:ℝ)^100 ≤ k := by exact_mod_cast hk
  refine ⟨?_,?_,?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    have h16 : (16:ℝ) ≤ d := le_trans (by norm_num) big
    calc
      (16:ℝ) ≤ d * (γ*d) := by nlinarith
      _ = γ * d^2 := by ring
      _ ≤ γ * d^25 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ d1 (by norm_num)) hγ.le
  · have a : (d:ℝ)^2 ≤ k := (pow_le_pow_right₀ d1 (by norm_num)).trans hkr
    have b : (d:ℝ) ≤ γ * k := by
      calc
        (d:ℝ) ≤ (γ*d) * d := by nlinarith
        _ = γ * d^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left a hγ.le
    have e : γ^2 * (k:ℝ)^2 = (γ*k)^2 := by ring
    rw [e]
    have : (10:ℝ)^20 ≤ γ*k := big.trans b
    nlinarith
  · have a : (32000:ℝ) * d^4 ≤ d^100 := by
      calc
        (32000:ℝ) * d^4 ≤ d * d^4 := mul_le_mul_of_nonneg_right
          (le_trans (by norm_num) big) (by positivity)
        _ = (d:ℝ)^5 := by ring
        _ ≤ _ := pow_le_pow_right₀ d1 (by norm_num)
    have b : 32 / delta γ ≤ 32000 * (d:ℝ)^4 := by
      unfold delta
      rw [div_le_iff₀ (by positivity)]
      calc
        (32:ℝ) = 32 * 1^4 := by norm_num
        _ ≤ 32 * (γ*d)^4 := by gcongr
        _ = _ := by ring
    exact b.trans (a.trans (hkr.trans (by exact_mod_cast kD)))

/-- Every rounded matching in the stated range can be corrected to a tiling. -/
theorem correction_exists : CorrectionExists := by
  obtain ⟨M,hM⟩ := uniform_budget (10^20)
  refine ⟨M,?_⟩
  intro r c hr hc _ ec h hrc _ A hA hd C P hP
  obtain ⟨h1,h2,h3,h4,_⟩ := hM h hrc
  have d0 : 0 < alphabet r := alphabet_pos hr
  have hγ : 0 < radius r ^ 4 := pow_pos (radius_pos hr) 4
  have hγ1 : radius r ^ 4 ≤ 1 := pow_le_one₀ (radius_pos hr).le (radius_le hr)
  have hk := size_lower hr
  have hD : size r * (1 + 96000*(alphabet r - 1)) = scale r := rfl
  have kD : size r ≤ scale r := hD ▸ Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨n1,n2,n3⟩ := correction_scale hγ h1 h4 hk kD
  exact hP.tiles hA hd ec (by norm_num) le_rfl d0 hr hc ((Nat.one_le_pow _ _ d0).trans hk)
    hγ hγ1 n1 n2 C hD ((Nat.pow_le_pow_right d0 (by decide)).trans (hk.trans kD)) n3
    (h2.trans kD) h3

end BrualdiShen.Crossing
