module

public import FixedProof.AffineJets
public import FixedProof.PolynomialJets

@[expose] public section

open Finset Function
open scoped ContDiff

namespace Nonlinear

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem polynomial_absorbed {a : ℝ} (ha : 0 < a) (d : ℕ) :
    ∃ C > 0, ∀ u : ℝ, 0 ≤ u →
      (1 + u) ^ d * Real.exp (-a * u ^ 2) ≤ C * Real.exp (-(a / 2) * u ^ 2) := by
  let K := Real.exp ((d : ℝ) ^ 2 / (2 * a))
  refine ⟨K, Real.exp_pos _, ?_⟩
  intro u hu
  have poly : (1 + u) ^ d ≤ Real.exp (d * u) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp u]) _
  have sq : (d : ℝ) * u ≤ a / 2 * u ^ 2 + (d : ℝ) ^ 2 / (2 * a) := by
    apply le_of_mul_le_mul_right _ ha
    rw [add_mul, show (d : ℝ) ^ 2 / (2 * a) * a = (d : ℝ) ^ 2 / 2 by field_simp]
    nlinarith only [sq_nonneg (a * u - d)]
  apply (mul_le_mul_of_nonneg_right poly (Real.exp_pos _).le).trans
  unfold K
  rw [← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [sq])

theorem decay_mul_temperate_chosen {N : ℕ} {G : I → E → ℝ} {a C : ℝ}
    (hG : SpatialBound N G) (ha : 0 < a) (hC : 0 ≤ C) :
    ∃ D > 0, ∀ {F : I → E → ℝ}, (∀ i, ContDiff ℝ ∞ (F i)) →
      (∀ i k, k ≤ N → ∀ x, ‖iteratedFDeriv ℝ k (F i) x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2)) →
      ∀ i k, k ≤ N → ∀ x,
        ‖iteratedFDeriv ℝ k (fun y => F i y * G i y) x‖ ≤ D * Real.exp (-(a / 2) * ‖x‖ ^ 2) := by
  obtain ⟨hg, e, M, M0, HM⟩ := hG
  obtain ⟨K, K0, HK⟩ := polynomial_absorbed ha e
  let D := (2 : ℝ) ^ N * (1 + C) * (1 + M) * K
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro F hF h i n hn x
  let w := Real.exp (-a * ‖x‖ ^ 2) * (1 + ‖x‖) ^ e
  have ab : w ≤ K * Real.exp (-(a / 2) * ‖x‖ ^ 2) := by
    simpa [w, mul_comm] using HK ‖x‖ (norm_nonneg _)
  calc
    _ ≤ ∑ j ∈ range (n + 1), (n.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j (F i) x‖ * ‖iteratedFDeriv ℝ (n - j) (G i) x‖ :=
      norm_iteratedFDeriv_mul_le (hF i) (hg i) x (by simp)
    _ ≤ ∑ j ∈ range (n + 1), (n.choose j : ℝ) * (C * M * w) := by
      apply sum_le_sum
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      calc
        _ ≤ (n.choose j : ℝ) * (C * Real.exp (-a * ‖x‖ ^ 2)) * (M * (1 + ‖x‖) ^ e) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (h i j (hjn.trans hn) x) (by positivity))
            (HM i (n - j) ((Nat.sub_le _ _).trans hn) x) (norm_nonneg _) (by positivity)
        _ = _ := by unfold w; ring
    _ = (2 : ℝ) ^ n * (C * M * w) := by
      rw [← sum_mul]
      have eq : (∑ j ∈ range (n + 1), (n.choose j : ℝ)) = (2 : ℝ) ^ n := by
        simpa [one_add_one_eq_two] using (add_pow (1 : ℝ) 1 n).symm
      rw [eq]
    _ ≤ (2 : ℝ) ^ N * ((1 + C) * (1 + M) * (K * Real.exp (-(a / 2) * ‖x‖ ^ 2))) := by
      have hpow : (2 : ℝ) ^ n ≤ 2 ^ N :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
      apply mul_le_mul hpow _ (by dsimp [w]; positivity) (by positivity)
      exact mul_le_mul (mul_le_mul (by linarith : C ≤ 1 + C)
        (by linarith : M ≤ 1 + M) M0 (by positivity)) ab
        (by dsimp [w]; positivity) (by positivity)
    _ = _ := by unfold D; ring

theorem decay_mul_temperate {N : ℕ} {F G : I → E → ℝ} {a C : ℝ}
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) (hG : SpatialBound N G)
    (ha : 0 < a) (hC : 0 ≤ C)
    (h : ∀ i k, k ≤ N → ∀ x, ‖iteratedFDeriv ℝ k (F i) x‖ ≤ C * Real.exp (-a * ‖x‖ ^ 2)) :
    ∃ D > 0, ∀ i k, k ≤ N → ∀ x,
      ‖iteratedFDeriv ℝ k (fun y => F i y * G i y) x‖ ≤ D * Real.exp (-(a / 2) * ‖x‖ ^ 2) := by
  obtain ⟨D, D0, HD⟩ := decay_mul_temperate_chosen hG ha hC
  exact ⟨D, D0, HD hF h⟩

end Nonlinear
