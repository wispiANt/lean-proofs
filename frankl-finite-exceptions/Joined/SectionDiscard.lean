module

public import Joined.SamplingTails

@[expose] public section

/-! Probability of the discarded types in §6.1(c). -/

open Finset LastTools WindowSlices

namespace Diffuse

theorem section_discard_tail {X : Type*} [DecidableEq X] {U E : Finset X}
    (hE : E ⊆ U) (d B r : ℕ) (hd : d ≤ U.card) (hr : 0 < r)
    (hSize : E.card = 2*B*r) (hp : (d:ℝ)/U.card ≤ (3/2)/(r:ℝ)) :
    sprob U d (fun X => 4*B < (X ∩ E).card) ≤ Real.exp (-(B:ℝ)/7) := by
  let μ := (d:ℝ)*E.card/U.card
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hμ : μ ≤ 3*(B:ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hp (show 0 ≤ (E.card:ℝ) by positivity)
    have hLeft : (d:ℝ)/U.card * E.card = μ := by unfold μ; ring
    have hRight : (3/2)/(r:ℝ)*E.card = 3*(B:ℝ) := by
      rw [hSize,Nat.cast_mul,Nat.cast_mul]
      push_cast
      field_simp [hr'.ne']
    rwa [hLeft,hRight] at hh
  have hu := (hypergeom_chernoff hE hd (Nat.cast_nonneg B : (0:ℝ) ≤ B)).1
  have hSub : sprob U d (fun X => 4*B < (X ∩ E).card) ≤
      sprob U d (fun X => μ+B ≤ ((X ∩ E).card:ℝ)) := by
    apply sprob_mono
    intro X _ _ hX
    have hx : (4:ℝ)*B < ((X ∩ E).card:ℝ) := by exact_mod_cast hX
    linarith only [hμ,hx]
  refine hSub.trans (hu.trans (Real.exp_le_exp.mpr ?_))
  by_cases hB : B = 0
  · simp [hB]
  · have hB' : (0:ℝ) < B := by exact_mod_cast Nat.pos_of_ne_zero hB
    have hden : 0 < 2*μ+2*(B:ℝ)/3 := by
      have : 0 ≤ μ := by unfold μ; positivity
      linarith
    have hUpper : 2*μ+2*(B:ℝ)/3 ≤ 7*(B:ℝ) := by linarith only [hμ,hB']
    have hh : (B:ℝ)/7 ≤ (B:ℝ)^2/(2*μ+2*(B:ℝ)/3) := by
      rw [div_le_div_iff₀ (by norm_num) hden]
      nlinarith only [mul_le_mul_of_nonneg_left hUpper hB'.le]
    simpa only [neg_div] using neg_le_neg hh

end Diffuse
