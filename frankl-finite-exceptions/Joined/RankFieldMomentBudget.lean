module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Joined.RoundingMomentTailSum
public import Joined.RoundingSignedTailSum

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

/-- A bounded rank probability has an L³ norm about its step
bounded by the cube root of its one-sided tail probability. -/
theorem rank_field_cubic_of_tail {Ω : Type*} [Fintype Ω] (V : Finset Ω)
    (f : Ω → ℝ) (hF : ∀ x ∈ V, f x ∈ Set.Icc 0 1) (z : ℤ) (P : ℝ)
    (hP : (𝔼 x ∈ V, |f x-(if z ≤ 0 then 1 else 0)|) ≤ P) :
    (𝔼 x ∈ V, |f x-(if z ≤ 0 then 1 else 0)|^3) ≤ P := by
  let a : ℝ := if z ≤ 0 then 1 else 0
  refine (expect_le_expect (fun x hx => ?_)).trans hP
  have h1 : |f x-a| ≤ 1 := by
    by_cases hz : z ≤ 0
    · rw [show a = 1 from if_pos hz,abs_of_nonpos (sub_nonpos.mpr (hF x hx).2)]
      linarith only [(hF x hx).1]
    · simpa only [a,if_neg hz,sub_zero,abs_of_nonneg (hF x hx).1] using (hF x hx).2
  have h0 := abs_nonneg (f x-a)
  have H : |f x-a|^2 ≤ 1 := pow_le_one₀ h0 h1
  change |f x-a|^3 ≤ |f x-a|
  rw [pow_succ]
  exact mul_le_of_le_one_left h0 H

/-- If a bounded rank field's linear deviations have a twelfth
power tail at scale S, its L³ deviations sum to O(S). -/
theorem rank_cubic_norm_sum {Ω : Type*} [Fintype Ω] (J : Finset ℤ) (N : ℕ)
    (hJ : J ⊆ Icc (-(N : ℤ)) (N : ℤ)) (V : ℤ → Finset Ω) (f : ℤ → Ω → ℝ)
    (S C : ℝ) (hS : 1 ≤ S) (hC : 0 ≤ C)
    (hF : ∀ z ∈ J, ∀ x ∈ V z, f z x ∈ Set.Icc 0 1)
    (hTail : ∀ z ∈ J, S ≤ |(z : ℝ)| →
      (𝔼 x ∈ V z, |f z x-(if z ≤ 0 then 1 else 0)|) ≤ C*(S/|(z : ℝ)|)^12) :
    (∑ z ∈ J, (𝔼 x ∈ V z, |f z x-(if z ≤ 0 then 1 else 0)|^3)^(1/3 : ℝ)) ≤
      4*(1+2*(C^(1/3 : ℝ)))*S := by
  let s (z : ℤ) := (𝔼 x ∈ V z, |f z x-(if z ≤ 0 then 1 else 0)|^3)^(1/3 : ℝ)
  apply rounding_signed_tail_sum S (C^(1/3 : ℝ)) hS (Real.rpow_nonneg hC _) N J hJ s
  · intro z hz
    have hE : 0 ≤ (𝔼 x ∈ V z, |f z x-(if z ≤ 0 then 1 else 0)|^3) :=
      expect_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _
    refine ⟨Real.rpow_nonneg hE _,?_⟩
    rw [← Real.one_rpow (1/3 : ℝ)]
    apply Real.rpow_le_rpow hE _ (by norm_num)
    apply rank_field_cubic_of_tail (V z) (f z) (hF z hz) z
    by_cases hV : (V z).Nonempty
    · apply le_trans (expect_le_expect (g := fun _ => (1 : ℝ)) ?_) (le_of_eq (expect_const hV _))
      intro x hx
      by_cases hz' : z ≤ 0
      · simp only [if_pos hz',abs_of_nonpos (sub_nonpos.mpr (hF z hz x hx).2)]
        linarith only [(hF z hz x hx).1]
      · simp only [if_neg hz',sub_zero,abs_of_nonneg (hF z hz x hx).1]
        exact (hF z hz x hx).2
    · simp [not_nonempty_iff_eq_empty.mp hV]
  · intro z hz hs
    have hL : 0 < |(z : ℝ)| := (zero_lt_one.trans_le hS).trans_le hs
    let b := S/|(z : ℝ)|
    have hb : b ∈ Set.Icc 0 1 :=
      ⟨div_nonneg (zero_le_one.trans hS) hL.le,(div_le_one hL).mpr hs⟩
    have hE : 0 ≤ (𝔼 x ∈ V z, |f z x-(if z ≤ 0 then 1 else 0)|^3) :=
      expect_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _
    have hU := rank_field_cubic_of_tail (V z) (f z) (hF z hz) z _ (hTail z hz hs)
    change s z ≤ C^(1/3 : ℝ)*b^2
    calc
      _ ≤ (C*b^12)^(1/3 : ℝ) := Real.rpow_le_rpow hE hU (by norm_num)
      _ = C^(1/3 : ℝ)*b^4 := by
        rw [Real.mul_rpow hC (pow_nonneg hb.1 _),← Real.rpow_natCast_mul hb.1]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by rw [show (4 : ℕ) = 2+2 by norm_num,pow_add]; exact
          mul_le_of_le_one_left (sq_nonneg _) ((pow_le_one₀ hb.1 hb.2 : b^2 ≤ 1)))
        (Real.rpow_nonneg hC _)

end WindowRanks
