module

public import Joined.Location.ProjectionMoments
public import Joined.Location.RegressionFinite

@[expose] public section

namespace Location

open Finset LastTools

variable {α : Type*} [DecidableEq α]

theorem smean_cauchy_schwarz (M : Finset α) (k : ℕ) (hk : k ≤ M.card)
    (f g : Finset α → ℝ) :
    (smean M k (fun X => f X*g X))^2 ≤
      smean M k (fun X => (f X)^2)*smean M k (fun X => (g X)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq (M.powersetCard k) f g
  have hN : 0 < (M.card.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  simp only [smean_eq,div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

/-- Bessel's inequality for the regression coefficients in the normalization
of §19.6. This includes functions without a range restriction. -/
theorem regression_energy_le (M : Finset α) (k : ℕ) (hk₀ : 0 < k) (hk : k < M.card)
    (g : Finset α → ℝ) :
    vfac M k * (∑ x ∈ M, regressionCoeff M k g x ^ 2) ≤
      (2*Real.pi) * smean M k (fun X => (g X)^2) := by
  let C := √(2*Real.pi)
  let p := (k:ℝ)/M.card
  let v := vfac M k
  let b := regressionCoeff M k g
  let B := ∑ x ∈ M, b x^2
  have hc : 0 < C := by dsimp [C]; positivity
  have hC : C^2 = 2*Real.pi := Real.sq_sqrt (by positivity)
  have hv : 0 < v := vfac_pos hk₀ hk
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk₀
  have hn : 1 < (M.card : ℝ) := by exact_mod_cast (show 1 < M.card by omega)
  have hp : 0 < p := div_pos (by positivity) (by linarith)
  have hvp : v ≤ p := by
    unfold v p vfac
    rw [div_mul_eq_div_div, div_le_iff₀ (by linarith : 0 < (M.card:ℝ)-1), div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right (by linarith : 0 < (M.card:ℝ))]
    nlinarith only [mul_nonneg (show 0 ≤ (k:ℝ) by positivity) (show 0 ≤ (k:ℝ)-1 by linarith)]
  have hB : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  have hb := regression_coeff_centered M k hk₀ hk g
  have he := regression_pairing M k hk₀ hk g b
  dsimp only at he
  change (∑ x ∈ M, b x) = 0 at hb
  rw [hb,mul_zero,mul_zero,sub_zero] at he
  have hP : C * smean M k (fun X => g X*∑ x ∈ X, b x) = p*B := by
    change _ = p * ∑ x ∈ M, b x*b x at he
    simpa only [← sq, B] using he
  have hM := smean_cauchy_schwarz M k hk.le g (fun X => ∑ x ∈ X, b x)
  rw [smean_sq' hk.le hb] at hM
  change _ ≤ _ * (v*B) at hM
  by_cases hB₀ : B = 0
  · change v*B ≤ _
    rw [hB₀,mul_zero]
    exact mul_nonneg (by positivity) (smean_nonneg fun _ _ _ => sq_nonneg _)
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB₀)
    have h := mul_le_mul_of_nonneg_left hM (sq_nonneg C)
    rw [← mul_pow, hP, mul_pow] at h
    have h' : p^2 * B ≤ C^2 * (smean M k (fun X => (g X)^2))*v := by
      apply le_of_mul_le_mul_right _ hBpos
      linarith only [h]
    have hsq : v^2 ≤ p^2 := (sq_le_sq₀ hv.le hp.le).2 hvp
    have h'' := (mul_le_mul_of_nonneg_right hsq hB).trans h'
    change v*B ≤ _
    apply le_of_mul_le_mul_right _ hv
    rw [← hC]
    nlinarith only [h'']

theorem regression_sub (M : Finset α) (k : ℕ) (g h : Finset α → ℝ) (i : α) :
    regressionCoeff M k (fun X => g X-h X) i =
      regressionCoeff M k g i-regressionCoeff M k h i := by
  have heq : smean M k (fun X => if i ∈ X then g X-h X else 0) =
      smean M k (fun X => if i ∈ X then g X else 0) -
        smean M k (fun X => if i ∈ X then h X else 0) := by
    rw [← smean_sub]
    apply smean_congr
    intro X _ _
    split_ifs <;> ring
  unfold regressionCoeff
  rw [heq,smean_sub,sub_div]
  ring

/-- Close tests have close regression in the variance norm. -/
theorem regression_test_l1_stability (M : Finset α) (k : ℕ) (hk₀ : 0 < k)
    (hk : k < M.card) (g h : Finset α → ℝ)
    (hg : ∀ X ∈ M.powersetCard k, g X ∈ Set.Icc 0 1)
    (hh : ∀ X ∈ M.powersetCard k, h X ∈ Set.Icc 0 1) :
    vfac M k * (∑ x ∈ M, (regressionCoeff M k g x-regressionCoeff M k h x)^2) ≤
      (2*Real.pi) * smean M k (fun X => |g X-h X|) := by
  have h := regression_energy_le M k hk₀ hk (fun X => g X-h X)
  simp_rw [regression_sub] at h
  refine h.trans (mul_le_mul_of_nonneg_left (smean_mono fun X hX hXk => ?_) (by positivity))
  have hG := hg X (mem_powersetCard.mpr ⟨hX,hXk⟩)
  have hH := hh X (mem_powersetCard.mpr ⟨hX,hXk⟩)
  rw [← sq_abs]
  rw [pow_two]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith only [hG.1,hH.2],
    by linarith only [hG.2,hH.1]⟩)


/-- The coarse positive-part normal bound in terms of the largest
coefficient, without standardizing the sampled score. -/
theorem score_posPart_sup_error (M : Finset α) (k : ℕ) (hk : k ≤ M.card)
    (u : α → ℝ) (hu : ∑ x ∈ M, u x = 0)
    (B : ℝ) (hB₀ : 0 ≤ B) (hB : ∀ x ∈ M, |u x| ≤ B) :
    |smean M k (fun X => max (∑ x ∈ X, u x) 0) -
      √(vfac M k * ∑ x ∈ M, u x^2) * phi 0| ≤ 6*B := by
  let Q := ∑ x ∈ M, u x^2
  have hQ : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  by_cases hQ₀ : Q = 0
  · have hu₀ : ∀ x ∈ M, u x = 0 := by
      intro x hx
      have h := (single_le_sum (f := fun x => (u x)^2)
        (fun _ _ => sq_nonneg _) hx : u x^2 ≤ Q)
      change u x^2 ≤ Q at h
      rw [hQ₀] at h
      exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))
    have hS : smean M k (fun X => max (∑ x ∈ X, u x) 0) = 0 := by
      refine (smean_congr fun X hX _ => ?_).trans (smean_const hk 0)
      rw [sum_eq_zero fun x hx => hu₀ x (hX hx), max_self]
    rw [hS]
    change |0-√(vfac M k*Q)*phi 0| ≤ _
    rw [hQ₀,mul_zero,Real.sqrt_zero,zero_mul,sub_zero,abs_zero]
    positivity
  have hQpos : 0 < Q := lt_of_le_of_ne hQ (Ne.symm hQ₀)
  have h₃ : ∑ x ∈ M, |u x|^3 ≤ B*Q := by
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    rw [pow_succ, sq_abs,mul_comm (u x^2)]
    exact mul_le_mul_of_nonneg_right (hB x hx) (sq_nonneg _)
  have h₄ : ∑ x ∈ M, u x^4 ≤ B^2*Q := by
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    have h := (sq_le_sq₀ (abs_nonneg _) hB₀).2 (hB x hx)
    rw [sq_abs] at h
    nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (u x))]
  have hcard : (1:ℝ) ≤ M.card := by
    have hm : M.Nonempty := by
      by_contra! he
      simp [Q,he] at hQ₀
    exact_mod_cast hm.card_pos
  have hC : √Q / M.card ≤ B := by
    rw [div_le_iff₀ (by linarith : 0 < (M.card:ℝ))]
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hQ,mul_pow]
    calc
      Q ≤ (M.card:ℝ)*B^2 := by
        rw [← nsmul_eq_mul,← sum_const]
        exact sum_le_sum fun x hx => by
          rw [← sq_abs (u x)]
          exact (sq_le_sq₀ (abs_nonneg _) hB₀).2 (hB x hx)
      _ ≤ _ := by
        have hN := mul_nonneg (show 0 ≤ (M.card:ℝ) by positivity) (sub_nonneg.mpr hcard)
        nlinarith only [mul_nonneg (sq_nonneg B) hN]
  have h := slice_posPart_error_of_moments M k hk u hu hQpos B B B hB₀ h₃ h₄ hC
  linarith only [h]

end Location
