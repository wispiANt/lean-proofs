module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic

@[expose] public section

open Filter Finset
open scoped Topology

namespace WindowRanks

/-- Finite version of the uniform-integrability step in §24.5,
applied to the difference after normalization by S. -/
theorem second_moment_limit_of_probability_and_power
    {Ω : ℕ → Type*} [∀ i, Fintype (Ω i)]
    (w X : (i : ℕ) → Ω i → ℝ) (p C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (hw : ∀ i a, 0 ≤ w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (hTail : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun i => ∑ a, if δ < |X i a| then w i a else 0) atTop (𝓝 0))
    (hMoment : ∀ᶠ i in atTop, ∑ a, w i a * |X i a|^p ≤ C) :
    Tendsto (fun i => ∑ a, w i a * (X i a)^2) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun i => hb.trans_le
      (sum_nonneg fun a _ => mul_nonneg (hw i a) (sq_nonneg _))
  · intro b hb
    let δ := Real.sqrt (b / 4)
    let L := (1 + 4 * C / b)^(1 / (p - 2))
    have hδ : 0 < δ := Real.sqrt_pos_of_pos (by positivity)
    have hU : 0 < 1 + 4 * C / b := by positivity
    have hL : 0 < L := Real.rpow_pos_of_pos hU _
    have hL' : L^(p - 2) = 1 + 4 * C / b := by
      unfold L
      rw [← Real.rpow_mul hU.le, one_div, inv_mul_cancel₀ (by linarith : p - 2 ≠ 0),
        Real.rpow_one]
    have hδ' : δ^2 = b / 4 := Real.sq_sqrt (by positivity)
    have hTailSmall := (tendsto_order.mp (hTail δ hδ)).2 (b / (4 * L^2)) (by positivity)
    filter_upwards [hTailSmall,hMoment] with i hT hM
    have H (a : Ω i) : (X i a)^2 ≤ δ^2 + L^2 * (if δ < |X i a| then 1 else 0) +
        |X i a|^p / L^(p - 2) := by
      have hPower : 0 ≤ |X i a|^p / L^(p - 2) := by positivity
      rw [← sq_abs]
      split_ifs with hz
      · by_cases hSmall : |X i a| ≤ L
        · have HA := pow_le_pow_left₀ (abs_nonneg (X i a)) hSmall 2
          nlinarith only [HA,hPower,sq_nonneg δ]
        · have hExp : 0 < p - 2 := sub_pos.mpr hp
          have hXpos : 0 < |X i a| := hL.trans (lt_of_not_ge hSmall)
          have hP : |X i a|^2 * L^(p - 2) ≤ |X i a|^p := by
            calc
              _ ≤ |X i a|^2 * |X i a|^(p - 2) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow hL.le (le_of_not_ge hSmall) hExp.le) (sq_nonneg _)
              _ = _ := by
                rw [← Real.rpow_natCast (abs (X i a)) 2, ← Real.rpow_add hXpos]
                congr 1
                push_cast
                ring
          have hP' := (le_div_iff₀ (Real.rpow_pos_of_pos hL _)).mpr hP
          nlinarith only [hP',sq_nonneg δ,sq_nonneg L]
      · have HA := pow_le_pow_left₀ (abs_nonneg (X i a)) (le_of_not_gt hz) 2
        nlinarith only [HA,hPower]
    have hM' : C / L^(p - 2) ≤ b / 4 := by
      rw [hL']
      apply (div_le_iff₀ hU).mpr
      field_simp [hb.ne']
      nlinarith only [hb]
    have hT' : L^2 * (∑ a, if δ < |X i a| then w i a else 0) < b / 4 := by
      have h := (lt_div_iff₀ (show 0 < 4 * L^2 by positivity)).mp hT
      nlinarith only [h]
    calc
      _ ≤ ∑ a, w i a * (δ^2 + L^2 * (if δ < |X i a| then 1 else 0) +
          |X i a|^p / L^(p - 2)) := sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (H a) (hw i a)
      _ = δ^2 + L^2 * (∑ a, if δ < |X i a| then w i a else 0) +
          (∑ a, w i a * |X i a|^p) / L^(p - 2) := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, hw₁, one_mul]
        congr 1
        · rw [mul_sum]
          congr 1
          apply sum_congr rfl
          intro a _
          split_ifs <;> ring
        · simp_rw [← mul_div_assoc, sum_div]
      _ < b := by
        have he := (div_le_div_of_nonneg_right hM (Real.rpow_nonneg hL.le (p - 2))).trans hM'
        linarith only [hδ',hT',he,hb]

end WindowRanks
