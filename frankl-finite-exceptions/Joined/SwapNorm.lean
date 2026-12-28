module

public import Joined.SwapOperator

@[expose] public section

open Finset

namespace WindowRanks

private theorem sum_mul_abs_bound {Ω : Type*} [Fintype Ω]
    (F X Y : Ω → ℝ) (B : ℝ) (hB : 0 ≤ B) (hF : ∀ x, |F x| ≤ B) :
    |∑ x, F x * X x * Y x| ≤
      B * (Real.sqrt (∑ x, X x^2) * Real.sqrt (∑ x, Y x^2)) := by
  have hX : 0 ≤ ∑ x, X x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hY : 0 ≤ ∑ x, Y x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun x => |X x|) (fun x => |Y x|)
  simp only [sq_abs] at hcs
  have hnonneg : (0 : ℝ) ≤ ∑ x, |X x| * |Y x| :=
    sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hh : (∑ x, |X x| * |Y x|) ≤ Real.sqrt (∑ x, X x^2) * Real.sqrt (∑ x, Y x^2) := by
    apply (sq_le_sq₀ hnonneg (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hX, Real.sq_sqrt hY]
    exact hcs
  calc
    _ ≤ ∑ x, |F x * X x * Y x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, B * (|X x| * |Y x|) := by
      apply sum_le_sum
      intro x _
      rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hF x) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = B * ∑ x, |X x| * |Y x| := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hh hB

/-- The Γ identity for the entire family, after moving each
transposition in the uniform finite sum. -/
theorem gamma_energy_identity {Ω Ι : Type*} [Fintype Ω] [Fintype Ι]
    (τ : Ι → Equiv.Perm Ω) (hτ : ∀ i, Function.Involutive (τ i)) (g : Ω → ℝ) :
    (∑ x, exchangeGamma τ g x ^ 2) =
      2 * (∑ x, g x * exchangeGamma τ g x * exchangeLaplacian τ g x) -
        ∑ i, ∑ x, g x * exchangeDiff (τ i) g x * exchangeDiff (τ i) (exchangeGamma τ g) x := by
  have hleft : (∑ i, ∑ x, exchangeGamma τ g x * exchangeDiff (τ i) g x ^ 2) =
      ∑ x, exchangeGamma τ g x ^ 2 := by
    rw [sum_comm]
    simp only [← mul_sum, exchangeGamma, pow_two]
  rw [← hleft]
  simp_rw [exchange_energy_integration _ (hτ _) g (exchangeGamma τ g)]
  rw [sum_sub_distrib, sum_neg_distrib, ← mul_sum]
  congr 1
  rw [sum_comm]
  simp only [← mul_sum]
  have hsum (x : Ω) : (∑ i, exchangeDiff (τ i) g x) = -exchangeLaplacian τ g x := by
    rw [exchangeLaplacian, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by unfold exchangeDiff; ring
  simp only [hsum, mul_neg, sum_neg_distrib, neg_neg]

private theorem gamma_difference_sum {Ω Ι : Type*} [Fintype Ι]
    (τ : Ι → Equiv.Perm Ω) (π : Ι → Equiv.Perm Ι)
    (hconj : ∀ i j x, τ (π i j) (τ i x) = τ i (τ j x)) (g : Ω → ℝ) (i : Ι) (x : Ω) :
    exchangeDiff (τ i) (exchangeGamma τ g) x =
      ∑ j, (exchangeDiff (τ (π i j)) g (τ i x) + exchangeDiff (τ j) g x) *
        exchangeDiff (τ j) (exchangeDiff (τ i) g) x := by
  have h := Equiv.sum_comp (π i) (fun j => exchangeDiff (τ j) g (τ i x) ^ 2)
  change (∑ j, exchangeDiff (τ j) g (τ i x)^2) - ∑ j, exchangeDiff (τ j) g x^2 = _
  rw [← h, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => exchange_mixed_difference (τ i) (τ j) (τ (π i j))
    (hconj i j) g x

private theorem gamma_cross_norm {Ω Ι : Type*} [Fintype Ω] [Fintype Ι]
    (τ : Ι → Equiv.Perm Ω) (π : Ι → Equiv.Perm Ι)
    (hτ : ∀ i, Function.Involutive (τ i)) (g : Ω → ℝ) :
    (∑ i, ∑ j, ∑ x, (exchangeDiff (τ i) g x *
      (exchangeDiff (τ (π i j)) g (τ i x) + exchangeDiff (τ j) g x))^2) ≤
      4 * ∑ x, exchangeGamma τ g x^2 := by
  have h₁ : (∑ i, ∑ j, ∑ x, exchangeDiff (τ i) g x ^ 2 *
      exchangeDiff (τ (π i j)) g (τ i x) ^ 2) = ∑ x, exchangeGamma τ g x^2 := by
    rw [← exchange_gamma_reindex τ hτ g]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [← mul_sum, exchangeGamma, Equiv.sum_comp (π i) (fun j => exchangeDiff (τ j) g (τ i x)^2)]
  have h₂ : (∑ i, ∑ j, ∑ x, exchangeDiff (τ i) g x ^ 2 *
      exchangeDiff (τ j) g x ^ 2) = ∑ x, exchangeGamma τ g x^2 := by
    have hi (i : Ι) :
        (∑ j, ∑ x, exchangeDiff (τ i) g x ^ 2 * exchangeDiff (τ j) g x ^ 2) =
          ∑ x, exchangeDiff (τ i) g x ^ 2 * exchangeGamma τ g x := by
      rw [sum_comm]
      simp only [← mul_sum, exchangeGamma]
    simp_rw [hi]
    rw [sum_comm]
    simp only [← sum_mul, exchangeGamma, pow_two]
  calc
    _ ≤ ∑ i, ∑ j, ∑ x, 2 * (exchangeDiff (τ i) g x ^ 2 *
      exchangeDiff (τ (π i j)) g (τ i x)^2 + exchangeDiff (τ i) g x ^ 2 * exchangeDiff (τ j) g x^2) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      apply sum_le_sum
      intro x _
      have h := sq_nonneg (exchangeDiff (τ (π i j)) g (τ i x) - exchangeDiff (τ j) g x)
      rw [mul_pow]
      nlinarith only [mul_nonneg h (sq_nonneg (exchangeDiff (τ i) g x))]
    _ = _ := by simp_rw [mul_add, sum_add_distrib, ← mul_sum, h₁, h₂]; ring

/-- The uniform exchange bound (24.4). Both operators use sums over
exchanges, so the normalization by the number of transpositions cancels. -/
theorem exchange_gamma_norm_bound {Ω Ι : Type*} [Fintype Ω] [Fintype Ι]
    (τ : Ι → Equiv.Perm Ω) (π : Ι → Equiv.Perm Ι)
    (hτ : ∀ i, Function.Involutive (τ i))
    (hconj : ∀ i j x, τ (π i j) (τ i x) = τ i (τ j x)) (g : Ω → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hmax : ∀ x, |g x| ≤ B) :
    Real.sqrt (∑ x, exchangeGamma τ g x ^ 2) ≤
      6 * B * Real.sqrt (∑ x, exchangeLaplacian τ g x ^ 2) := by
  let A := ∑ x, exchangeGamma τ g x ^ 2
  let D := ∑ x, exchangeLaplacian τ g x ^ 2
  let cross := ∑ i, ∑ x, g x * exchangeDiff (τ i) g x * exchangeDiff (τ i) (exchangeGamma τ g) x
  have hA : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have hD : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  have hmain := sum_mul_abs_bound g (exchangeGamma τ g) (exchangeLaplacian τ g) B hB hmax
  have hcross : |cross| ≤ B * ((2 * Real.sqrt A) * (2 * Real.sqrt D)) := by
    let E (t : Ι × Ι × Ω) := exchangeDiff (τ t.1) g t.2.2 *
      (exchangeDiff (τ (π t.1 t.2.1)) g (τ t.1 t.2.2) + exchangeDiff (τ t.2.1) g t.2.2)
    let M (t : Ι × Ι × Ω) := exchangeDiff (τ t.2.1) (exchangeDiff (τ t.1) g) t.2.2
    have hprod (F : Ι × Ι × Ω → ℝ) :
        ∑ t, F t = ∑ i, ∑ j, ∑ x, F (i,j,x) := by
      rw [← univ_product_univ, sum_product]
      apply sum_congr rfl
      intro i _
      rw [← univ_product_univ, sum_product]
    have h := sum_mul_abs_bound (fun t : Ι × Ι × Ω => g t.2.2) E M B hB (fun t => hmax t.2.2)
    rw [hprod (fun t => g t.2.2 * E t * M t), hprod (fun t => E t ^ 2), hprod (fun t => M t ^ 2)] at h
    have hE : (∑ i, ∑ j, ∑ x, E (i,j,x)^2) ≤ 4 * A := gamma_cross_norm τ π hτ g
    have hM : (∑ i, ∑ j, ∑ x, M (i,j,x)^2) = 4 * D := mixed_exchange_square_sum τ π hτ hconj g
    have hcrossEq : cross = ∑ i, ∑ j, ∑ x, g x * E (i,j,x) * M (i,j,x) := by
      unfold cross
      apply sum_congr rfl
      intro i _
      simp_rw [gamma_difference_sum τ π hconj, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro x _
      dsimp [E,M]
      ring
    rw [hcrossEq]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hB)
    have hE' := Real.sqrt_le_sqrt hE
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at hE'
    rw [hM, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h4] at hE' ⊢
    exact mul_le_mul_of_nonneg_right hE' (by positivity)
  have hEq := gamma_energy_identity τ hτ g
  change Real.sqrt A ≤ 6 * B * Real.sqrt D
  by_cases hA₀ : A = 0
  · rw [hA₀, Real.sqrt_zero]
    positivity
  have hpos : 0 < Real.sqrt A := Real.sqrt_pos.2 (lt_of_le_of_ne hA (Ne.symm hA₀))
  apply le_of_mul_le_mul_right _ hpos
  have h₁ := (le_abs_self _).trans hmain
  have h₂ := (neg_le_abs cross).trans hcross
  have hs := Real.sq_sqrt hA
  change A = 2 * (∑ x, g x * exchangeGamma τ g x * exchangeLaplacian τ g x) - cross at hEq
  nlinarith only [hEq, h₁, h₂, hs]

end WindowRanks
