module

public import Joined.Location.ClipGain
public import Joined.Location.EndMixBounds

@[expose] public section

namespace Location

open Finset LastTools

/-- The zero-rank atom converts the end gain into the power 5/6
required by the first clip. The sixth moment is stated explicitly. -/
theorem extreme_cell_projection {α : Type*} [DecidableEq α] (M : Finset α) (k : ℕ)
    (hk : k ≤ M.card) (J : Finset α → ℕ) (W : ℕ → ℝ) (μ E Y H : ℝ)
    (hμ : smean M k (fun X => (J X:ℝ)) = μ)
    (hW : Monotone W) (hW₀ : ∀ j, 0 ≤ W j ∧ W j ≤ 1)
    (hH : smean M k (fun X => |(J X:ℝ)-μ|^(6:ℝ)) ≤ H)
    (hE : 0 < E) (hY : 0 ≤ Y)
    (hPay : E*smean M k (fun X => W (J X)-W 0) ≤ Y) :
    |smean M k (fun X => (W (J X))*((J X:ℝ)-μ))| ≤
      (Y/E)^(5/6:ℝ)*H^(1/6:ℝ) := by
  let w (X : Finset α) := W (J X)-W 0
  let B (X : Finset α) := (J X:ℝ)-μ
  have hw (X : Finset α) : 0 ≤ w X ∧ w X ≤ 1 := by
    dsimp [w]
    exact ⟨sub_nonneg.mpr (hW (Nat.zero_le _)),by linarith [(hW₀ (J X)).2,(hW₀ 0).1]⟩
  have hB : smean M k B = 0 := by
    dsimp [B]
    rw [smean_sub,smean_const hk,hμ,sub_self]
  have hId : smean M k (fun X => W (J X)*B X) =
      smean M k (fun X => w X*B X) := by
    have h := smean_mul_left (M := M) k (W 0) B
    rw [hB,mul_zero] at h
    simp only [w,sub_mul,smean_sub,h,sub_zero]
  change |smean M k (fun X => W (J X)*B X)| ≤ _
  rw [hId]
  have h := slice_weighted_holder M k w B 6 (by norm_num) hw
  have hExp₁ : 1-(6:ℝ)⁻¹ = 5/6 := by norm_num
  have hExp₂ : (6:ℝ)⁻¹ = 1/6 := by norm_num
  rw [hExp₁,hExp₂] at h
  have h₁ : 0 ≤ smean M k w := smean_nonneg fun X _ _ => (hw X).1
  have h₂ : 0 ≤ smean M k (fun X => |B X|^(6:ℝ)) :=
    smean_nonneg fun _ _ _ => Real.rpow_nonneg (abs_nonneg _) _
  have hPay' : smean M k w ≤ Y/E := (le_div_iff₀ hE).2 (by simpa only [mul_comm] using hPay)
  refine h.trans (mul_le_mul (Real.rpow_le_rpow h₁ hPay' (by norm_num))
    (Real.rpow_le_rpow h₂ hH (by norm_num)) (Real.rpow_nonneg h₂ _) (Real.rpow_nonneg (div_nonneg hY hE.le) _))

end Location
