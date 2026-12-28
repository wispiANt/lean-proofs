module

public import Joined.SwapEnergy

@[expose] public section

open Finset

namespace WindowRanks

/-- Sums of one-label exchange increments, before normalization by the
number of exchanges. The estimate is homogeneous in that normalization. -/
noncomputable def exchangeLaplacian {Ω Ι : Type*} [Fintype Ι]
    (τ : Ι → Equiv.Perm Ω) (g : Ω → ℝ) (x : Ω) : ℝ :=
  ∑ i, (g x - g (τ i x))

noncomputable def exchangeGamma {Ω Ι : Type*} [Fintype Ι]
    (τ : Ι → Equiv.Perm Ω) (g : Ω → ℝ) (x : Ω) : ℝ :=
  ∑ i, exchangeDiff (τ i) g x ^ 2

/-- A family of exchanges preserved by conjugation commutes with its
Laplacian. In a uniform transposition family, conjugation permutes
the unordered pair indexing a transposition. -/
theorem exchange_laplacian_commutes {Ω Ι : Type*} [Fintype Ι]
    (τ : Ι → Equiv.Perm Ω) (π : Ι → Equiv.Perm Ι)
    (hconj : ∀ i j x, τ (π i j) (τ i x) = τ i (τ j x)) (i : Ι)
    (g : Ω → ℝ) (x : Ω) :
    exchangeLaplacian τ (exchangeDiff (τ i) g) x =
      exchangeDiff (τ i) (exchangeLaplacian τ g) x := by
  unfold exchangeLaplacian exchangeDiff
  rw [← sum_sub_distrib]
  have hleft : (∑ j, g (τ j (τ i x))) = ∑ j, g (τ i (τ j x)) := by
    have hperm := Equiv.sum_comp (π i) (fun j => g (τ j (τ i x)))
    simp_rw [hconj i] at hperm
    exact hperm.symm
  simp only [sum_sub_distrib]
  rw [hleft]
  ring

private theorem exchange_bilinear {Ω : Type*} [Fintype Ω] (σ : Equiv.Perm Ω)
    (hσ : Function.Involutive σ) (g F : Ω → ℝ) :
    (∑ x, exchangeDiff σ g x * exchangeDiff σ F x) =
      -(2 * ∑ x, F x * exchangeDiff σ g x) := by
  have hs : (∑ x, exchangeDiff σ g x * F (σ x)) =
      -(∑ x, exchangeDiff σ g x * F x) := by
    rw [← Equiv.sum_comp σ (fun x => exchangeDiff σ g x * F (σ x)), ← sum_neg_distrib]
    exact sum_congr rfl fun x _ => by unfold exchangeDiff; rw [hσ x]; ring
  calc
    _ = (∑ x, exchangeDiff σ g x * F (σ x)) - ∑ x, exchangeDiff σ g x * F x := by
      simp only [← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by unfold exchangeDiff; ring
    _ = _ := by rw [hs]; simp_rw [mul_comm (F _)]; ring

/-- The mixed exchange square sum equals four times the squared
Laplacian norm, for an involutive conjugation-invariant family. -/
theorem mixed_exchange_square_sum {Ω Ι : Type*} [Fintype Ω] [Fintype Ι]
    (τ : Ι → Equiv.Perm Ω) (π : Ι → Equiv.Perm Ι)
    (hτ : ∀ i, Function.Involutive (τ i))
    (hconj : ∀ i j x, τ (π i j) (τ i x) = τ i (τ j x)) (g : Ω → ℝ) :
    (∑ i, ∑ j, ∑ x, exchangeDiff (τ j) (exchangeDiff (τ i) g) x ^ 2) =
      4 * ∑ x, exchangeLaplacian τ g x ^ 2 := by
  have hsum (F G : Ω → ℝ) :
      (∑ j, ∑ x, F x * exchangeDiff (τ j) G x) =
        -(∑ x, F x * exchangeLaplacian τ G x) := by
    rw [sum_comm]
    simp only [← mul_sum, exchangeLaplacian, ← sum_neg_distrib, ← mul_neg]
    exact sum_congr rfl fun x _ => congrArg (fun z => F x * z)
      (sum_congr rfl fun j _ => by unfold exchangeDiff; ring)
  have h₁ (i : Ι) :
      (∑ j, ∑ x, exchangeDiff (τ j) (exchangeDiff (τ i) g) x ^ 2) =
        2 * ∑ x, exchangeDiff (τ i) g x * exchangeDiff (τ i) (exchangeLaplacian τ g) x := by
    simp_rw [exchange_square_sum _ (hτ _)]
    rw [sum_neg_distrib, ← mul_sum, hsum, mul_neg, neg_neg]
    simp_rw [exchange_laplacian_commutes τ π hconj]
  have h₂ : (∑ i, ∑ x, exchangeDiff (τ i) g x * exchangeDiff (τ i) (exchangeLaplacian τ g) x) =
      2 * ∑ x, exchangeLaplacian τ g x ^ 2 := by
    simp_rw [exchange_bilinear _ (hτ _)]
    rw [sum_neg_distrib, ← mul_sum, hsum, mul_neg, neg_neg]
    simp [pow_two]
  rw [sum_congr rfl (fun i _ => h₁ i), ← mul_sum, h₂, ← mul_assoc]
  norm_num

/-- Moving the observation in one of the two exchange factors gives
the exact squared-energy identity needed for Cauchy–Schwarz. -/
theorem exchange_gamma_reindex {Ω Ι : Type*} [Fintype Ω] [Fintype Ι]
    (τ : Ι → Equiv.Perm Ω) (hτ : ∀ i, Function.Involutive (τ i)) (g : Ω → ℝ) :
    (∑ i, ∑ x, exchangeDiff (τ i) g x ^ 2 * exchangeGamma τ g (τ i x)) =
      ∑ x, exchangeGamma τ g x ^ 2 := by
  simp_rw [exchange_move_square _ (hτ _) g (exchangeGamma τ g)]
  rw [sum_comm]
  simp only [← sum_mul, exchangeGamma, pow_two]

end WindowRanks
