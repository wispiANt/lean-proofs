module

public import Joined.FrozenProductInclusion

@[expose] public section

open Finset Window Last.Lev
open scoped BigOperators

namespace WindowRanks

private theorem split_complement_mean {n k : ℕ} (A : Row n) (hA : A.card = k+k) (F : Row n → ℝ) :
    (𝔼 U ∈ A.powersetCard k, F (A \ U)) = 𝔼 U ∈ A.powersetCard k, F U := by
  have H := frozen_split_sum_mean A hA F
  rw [expect_add_distrib] at H
  change (𝔼 U ∈ A.powersetCard k, F U) + (𝔼 U ∈ A.powersetCard k, F (A \ U)) =
    2*(𝔼 U ∈ A.powersetCard k, F U) at H
  linarith only [H]

theorem split_product_complement_mean {n m k l : ℕ} (A : Row n) (B : Row m)
    (hA : A.card = k+k) (hB : B.card = l+l) (F : Row n → Row m → ℝ) :
    (𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, F (A \ U) (B \ V)) =
      𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, F U V := by
  have H (U : Row n) : (𝔼 V ∈ B.powersetCard l, F (A \ U) (B \ V)) =
      𝔼 V ∈ B.powersetCard l, F (A \ U) V := split_complement_mean B hB _
  rw [expect_congr rfl (fun U _ => H U)]
  exact split_complement_mean A hA (fun U => 𝔼 V ∈ B.powersetCard l, F U V)

private theorem split_product_variance_about_mean {n m k l : ℕ} (A : Row n) (B : Row m)
    (hA : A.card = k+k) (hB : B.card = l+l) (F : Row n → Row m → ℝ) :
    let μ := 2*(𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, F U V)
    (𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l,
      (F U V+F (A \ U) (B \ V)-μ)^2) =
      (𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, (F U V+F (A \ U) (B \ V))^2)-μ^2 := by
  intro μ
  have hNA : (A.powersetCard k).Nonempty := by rw [powersetCard_nonempty,hA]; omega
  have hNB : (B.powersetCard l).Nonempty := by rw [powersetCard_nonempty,hB]; omega
  have h (U : Row n) (V : Row m) : (F U V+F (A \ U) (B \ V)-μ)^2 =
      ((F U V+F (A \ U) (B \ V))^2-2*μ*(F U V+F (A \ U) (B \ V)))+μ^2 := by ring
  simp only [h,expect_add_distrib,expect_sub_distrib,← mul_expect,expect_const hNA,expect_const hNB]
  rw [split_product_complement_mean A B hA hB F]
  dsimp only [μ]
  ring

/-- The exact split variance on a pure two-part degree has the
inside/outside product multipliers of §24.3(5). -/
theorem frozen_split_bidegree_variance {n m k l i j : ℕ} (hk : k+k ≤ n) (hl : l+l ≤ m)
    (F : Row n → Row m → ℝ)
    (hi : ∀ V ∈ slice m l, Last.Level (univ : Row n) k i (fun U => F U V))
    (hj : ∀ U ∈ slice n k, Last.Level (univ : Row m) l j (F U)) :
    let p := (k.descFactorial i : ℝ)*(n-(k+k)).descFactorial i /
      (((k+k).descFactorial i : ℝ)*(n-k).descFactorial i)
    let q := (l.descFactorial j : ℝ)*(m-(l+l)).descFactorial j /
      (((l+l).descFactorial j : ℝ)*(m-l).descFactorial j)
    let lam₁ := (-1 : ℝ)^i*Last.fall n k k i
    let lam₂ := (-1 : ℝ)^j*Last.fall m l l j
    (𝔼 A ∈ slice n (k+k), 𝔼 B ∈ slice m (l+l),
      𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l,
      (F U V+F (A \ U) (B \ V)-2*(𝔼 U' ∈ A.powersetCard k, 𝔼 V' ∈ B.powersetCard l, F U' V'))^2) =
    (2*(1+lam₁*lam₂)-4*(p*q))*(𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, (F U V)^2) := by
  intro p q lam₁ lam₂
  have hS (A : Row n) (hA : A ∈ slice n (k+k)) :=
    expect_congr (s := slice m (l+l)) rfl fun B hB =>
      split_product_variance_about_mean A B (mem_powersetCard.mp hA).2 (mem_powersetCard.mp hB).2 F
  rw [expect_congr rfl hS]
  have hSq (A U : Row n) (B V : Row m) : (F U V+F (A \ U) (B \ V))^2 =
      (F U V)^2+(F (A \ U) (B \ V))^2+2*(F U V*F (A \ U) (B \ V)) := by ring
  simp only [hSq,expect_add_distrib,expect_sub_distrib,← mul_expect,mul_pow]
  have hFirst : (𝔼 A ∈ slice n (k+k), 𝔼 B ∈ slice m (l+l),
      𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, (F U V)^2) =
      𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, (F U V)^2 := by
    have h (A : Row n) :
        (𝔼 B ∈ slice m (l+l), 𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, (F U V)^2) =
        𝔼 U ∈ A.powersetCard k, 𝔼 B ∈ slice m (l+l), 𝔼 V ∈ B.powersetCard l, (F U V)^2 :=
      expect_comm _ _ _
    simp only [h,frozen_split_marginal hl,frozen_split_marginal hk]
  have hSecond : (𝔼 A ∈ slice n (k+k), 𝔼 B ∈ slice m (l+l),
      𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, (F (A \ U) (B \ V))^2) =
      𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, (F U V)^2 := by
    refine (expect_congr rfl (fun A hA => expect_congr rfl (fun B hB =>
      split_product_complement_mean A B (mem_powersetCard.mp hA).2
        (mem_powersetCard.mp hB).2 (fun U V => (F U V)^2)))).trans hFirst
  have hCross := frozen_split_bidegree_cross hk hl F hi hj
  have hInc := frozen_product_inclusion_multiplier hk hl F hi hj
  rw [hFirst,hSecond,hCross,hInc]
  dsimp only [p,q,lam₁,lam₂]
  ring

end WindowRanks
