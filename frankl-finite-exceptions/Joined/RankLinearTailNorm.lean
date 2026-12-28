module

public import Joined.RankFieldMomentBudget

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks
set_option maxHeartbeats 450000

/-- A bounded passing field's second and third moment norms are
both controlled by the cube root of its one-sided deviation. -/
theorem rank_linear_tail_bounds_two_norms {Ω : Type*} [Fintype Ω] (V : Finset Ω)
    (f : Ω → ℝ) (hF : ∀ x ∈ V, f x ∈ Set.Icc 0 1) (z : ℤ) :
    let g (x : Ω) := f x-(if z ≤ 0 then 1 else 0)
    let P := 𝔼 x ∈ V, |g x|
    Real.sqrt (𝔼 x ∈ V, (g x)^2) ≤ P^(1/3 : ℝ) ∧
      (𝔼 x ∈ V, |g x|^3)^(1/3 : ℝ) ≤ P^(1/3 : ℝ) := by
  intro g P
  have h (x : Ω) (hx : x ∈ V) : |g x| ≤ 1 := by
    by_cases hz : z ≤ 0
    · simp only [g,if_pos hz,abs_of_nonpos (sub_nonpos.mpr (hF x hx).2)]
      linarith only [(hF x hx).1]
    · simpa only [g,if_neg hz,sub_zero,abs_of_nonneg (hF x hx).1] using (hF x hx).2
  have hP₀ : 0 ≤ P := expect_nonneg fun _ _ => abs_nonneg _
  have hP₁ : P ≤ 1 := by
    by_cases hV : V.Nonempty
    · exact (expect_le_expect h).trans_eq (expect_const hV _)
    · simpa only [P,not_nonempty_iff_eq_empty.mp hV,expect_empty] using (zero_le_one : (0 : ℝ) ≤ 1)
  have hS : (𝔼 x ∈ V, (g x)^2) ≤ P := by
    apply expect_le_expect
    intro x hx
    rw [← sq_abs]
    simpa only [pow_two] using mul_le_of_le_one_left (abs_nonneg (g x)) (h x hx)
  constructor
  · refine (Real.sqrt_le_sqrt hS).trans ?_
    rw [Real.sqrt_eq_rpow]
    rcases hP₀.eq_or_lt with he | he
    · simp [← he]
    · exact Real.rpow_le_rpow_of_exponent_ge he hP₁ (by norm_num)
  · exact Real.rpow_le_rpow (expect_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _)
      (rank_field_cubic_of_tail V f hF z P le_rfl) (by norm_num)

/-- The cube roots of the actual rank deviations admit a summable
envelope from a twelfth moment bound. -/
theorem rank_linear_tail_norm_sum (J : Finset ℤ) (N : ℕ)
    (hJ : J ⊆ Icc (-(N : ℤ)) (N : ℤ)) (P : ℤ → ℝ)
    (S C : ℝ) (hS : 1 ≤ S) (hC : 0 ≤ C)
    (hP : ∀ z ∈ J, P z ∈ Set.Icc 0 1)
    (hTail : ∀ z ∈ J, S ≤ |(z : ℝ)| → P z ≤ C*(S/|(z : ℝ)|)^12) :
    (∑ z ∈ J, (P z)^(1/3 : ℝ)) ≤ 4*(1+2*(C^(1/3 : ℝ)))*S := by
  apply rounding_signed_tail_sum S (C^(1/3 : ℝ)) hS (Real.rpow_nonneg hC _) N J hJ
  · intro z hz
    refine ⟨Real.rpow_nonneg (hP z hz).1 _,?_⟩
    exact (Real.rpow_le_rpow (hP z hz).1 (hP z hz).2
      (show (0 : ℝ) ≤ 1/3 by norm_num)).trans_eq (Real.one_rpow _)
  · intro z hz hs
    let b := S/|(z : ℝ)|
    have hZ : 0 < |(z : ℝ)| := (zero_lt_one.trans_le hS).trans_le hs
    have hb : b ∈ Set.Icc 0 1 :=
      ⟨div_nonneg (zero_le_one.trans hS) hZ.le,(div_le_one hZ).mpr hs⟩
    calc
      _ ≤ (C*b^12)^(1/3 : ℝ) := Real.rpow_le_rpow (hP z hz).1 (hTail z hz hs) (by norm_num)
      _ = C^(1/3 : ℝ)*b^4 := by
        rw [Real.mul_rpow hC (pow_nonneg hb.1 _),← Real.rpow_natCast_mul hb.1]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by rw [show (4 : ℕ) = 2+2 by norm_num,pow_add]; exact
          mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hb.1 hb.2))
        (Real.rpow_nonneg hC _)

end WindowRanks
