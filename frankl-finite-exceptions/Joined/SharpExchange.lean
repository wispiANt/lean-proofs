module

public import Joined.Exchange
public import Joined.LastTools.SliceNormal

@[expose] public section

open Finset
open Window
open LastTools
open scoped BigOperators

namespace WindowCompare

private theorem mean_abs {α : Type*} (S : Finset α) (f : α → ℝ) :
    |expectation S f| ≤ expectation S (fun x => |f x|) := by
  unfold expectation
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (S.card : ℝ))]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

private theorem cube_difference (x y : ℝ) :
    |x^2 - y^2| * |x - y| ≤ 4 * (|x|^3 + |y|^3) := by
  have hsum : |x + y| ≤ |x| + |y| := abs_add_le _ _
  have hdiff : |x - y| ≤ |x| + |y| := abs_sub _ _
  rw [show x^2 - y^2 = (x + y) * (x - y) by ring, abs_mul]
  calc
    _ ≤ (|x| + |y|) * (|x| + |y|) * (|x| + |y|) :=
      mul_le_mul (mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)) hdiff
        (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      have h : 0 ≤ (|x| - |y|)^2 * (|x| + |y|) := mul_nonneg (sq_nonneg _) (by positivity)
      nlinarith

/-- The centered-square contribution in the proof of §2.12. It is
controlled by a mixed exchange moment, rather than by its variance. -/
theorem smooth_square_pairing {n k : ℕ} (hk0 : 0 < k) (hkn : k < n)
    (b : Fin n → ℝ) (hb : Centered b) (f : ℝ → ℝ)
    (hf : ∀ x y, |f x - f y| ≤ |x-y|) :
    let κ := (n : ℝ) / (k * ((n : ℝ) - k))
    let q i := b i ^ 2 - (∑ j, b j ^ 2) / (n : ℝ)
    |expectation (slice n k) (fun X => score q X * f (score b X))| ≤
      expectation (slice n k) (fun X => expectation (exchanges X)
        (fun xy => 4 * (|b xy.1|^3 + |b xy.2|^3))) / (2 * κ) := by
  classical
  let κ := (n : ℝ) / (k * ((n : ℝ) - k))
  let q i := b i ^ 2 - (∑ j, b j ^ 2) / (n : ℝ)
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk : 0 < (k : ℝ) := by exact_mod_cast hk0
  have hnk : 0 < (n : ℝ) - k := sub_pos.mpr (by exact_mod_cast hkn)
  have hκ : 0 < κ := div_pos hn (mul_pos hk hnk)
  have hq : Centered q := by
    simp only [Centered, q, sum_sub_distrib, sum_const, nsmul_eq_mul,
      card_univ, Fintype.card_fin, mul_div_cancel₀ _ hn.ne', sub_self]
  obtain ⟨_, hpair⟩ := exchange_identity n k hk0 hkn b q hb hq
  change |expectation (slice n k) (fun X => score q X * f (score b X))| ≤ _
  rw [hpair f, abs_div, abs_of_pos (mul_pos (by norm_num) hκ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (mean_abs _ _).trans ?_
  unfold expectation
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro X _
  refine (mean_abs _ _).trans ?_
  unfold expectation
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro xy _
  have he := hf (score b X + exchangeDelta b xy) (score b X)
  rw [add_sub_cancel_left] at he
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans ?_
  have hΔ : exchangeDelta q xy = b xy.2 ^ 2 - b xy.1 ^ 2 := by
    unfold exchangeDelta q
    ring
  rw [hΔ]
  simpa only [exchangeDelta, add_comm] using cube_difference (b xy.2) (b xy.1)

end WindowCompare
