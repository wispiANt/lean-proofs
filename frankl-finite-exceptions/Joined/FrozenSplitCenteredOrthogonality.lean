module

public import Joined.FrozenSplitBidegreeOrthogonality
public import Joined.FrozenSplitProductVariance

@[expose] public section

open Finset Window Last.Lev
open scoped BigOperators

namespace WindowRanks

/-- The centered sum of the two rows of a fixed aggregate. -/
noncomputable def frozenSplitCentered {n m : ℕ} (k l : ℕ) (F : Row n → Row m → ℝ)
    (A : Row n) (B : Row m) (U : Row n) (V : Row m) : ℝ :=
  F U V+F (A \ U) (B \ V)-((2 : ℕ) : ℝ)*Last.Lev.realExpect (A.powersetCard k) (fun U' => Last.Lev.realExpect (B.powersetCard l) (F U'))

theorem split_product_first_marginal {n m k l : ℕ} (hk : k+k ≤ n)
    (hl : l+l ≤ m) (F : Row n → Row m → ℝ) :
    (𝔼 A ∈ slice n (k+k), 𝔼 B ∈ slice m (l+l),
      𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, F U V) =
    𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, F U V := by
  have h (A : Row n) :
      (𝔼 B ∈ slice m (l+l), 𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, F U V) =
      𝔼 U ∈ A.powersetCard k, 𝔼 B ∈ slice m (l+l), 𝔼 V ∈ B.powersetCard l, F U V :=
    expect_comm _ _ _
  simp only [h,frozen_split_marginal hl,frozen_split_marginal hk]

private theorem split_product_cross_pairing {n m k l i j : ℕ} (hk : k+k ≤ n) (hl : l+l ≤ m)
    (F G : Row n → Row m → ℝ)
    (hi : ∀ V ∈ slice m l, Last.Level (univ : Row n) k i (fun U => G U V))
    (hj : ∀ U ∈ slice n k, Last.Level (univ : Row m) l j (G U)) :
    (𝔼 A ∈ slice n (k+k), 𝔼 B ∈ slice m (l+l),
      𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, F U V * G (A \ U) (B \ V)) =
      (((-1 : ℝ)^i*Last.fall n k k i)*((-1 : ℝ)^j*Last.fall m l l j))*
        (𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, F U V*G U V) := by
  rw [← frozen_split_product_disintegration (fun U V U' V' => F U V*G U' V')]
  have h (U : Row n) (hU : U ∈ slice n k) (V : Row m) (hV : V ∈ slice m l) :
      (𝔼 U' ∈ Uᶜ.powersetCard k, 𝔼 V' ∈ Vᶜ.powersetCard l, F U V*G U' V') =
      (((-1 : ℝ)^i*Last.fall n k k i)*((-1 : ℝ)^j*Last.fall m l l j))*(F U V*G U V) := by
    have key := Last.level_e (I := (univ : Row n)) (I' := (univ : Row m))
      (by simpa using hk) (by simpa using hl) hi hj U hU V hV
    simp only [show univ \ U = Uᶜ from rfl,show univ \ V = Vᶜ from rfl,
      card_univ,Fintype.card_fin] at key
    simp only [← mul_expect,key]
    ring
  rw [expect_congr rfl (fun U hU => expect_congr rfl (h U hU))]
  simp only [← mul_expect]

private theorem split_product_center_covariance {n m k l : ℕ} (A : Row n) (B : Row m)
    (hA : A.card = k+k) (hB : B.card = l+l) (F G : Row n → Row m → ℝ) :
    (𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l,
      frozenSplitCentered k l F A B U V*frozenSplitCentered k l G A B U V) =
    (𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l,
      (F U V*G U V + F U V*G (A \ U) (B \ V) +
        G U V*F (A \ U) (B \ V) + F (A \ U) (B \ V)*G (A \ U) (B \ V))) -
    4*((𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, F U V)*
      (𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, G U V)) := by
  let f := 𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, F U V
  let g := 𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, G U V
  have hNA : (A.powersetCard k).Nonempty := by rw [powersetCard_nonempty,hA]; omega
  have hNB : (B.powersetCard l).Nonempty := by rw [powersetCard_nonempty,hB]; omega
  have h (U : Row n) (V : Row m) :
      frozenSplitCentered k l F A B U V*frozenSplitCentered k l G A B U V =
      (F U V*G U V + F U V*G (A \ U) (B \ V) +
        G U V*F (A \ U) (B \ V) + F (A \ U) (B \ V)*G (A \ U) (B \ V)) -
      (2*g)*(F U V+F (A \ U) (B \ V)) -
      (2*f)*(G U V+G (A \ U) (B \ V)) + 4*(f*g) := by
    change (F U V+F (A \ U) (B \ V)-2*f)*(G U V+G (A \ U) (B \ V)-2*g) = _
    ring
  simp only [h,expect_add_distrib,expect_sub_distrib,← mul_expect,expect_const hNA,expect_const hNB]
  rw [split_product_complement_mean A B hA hB F,split_product_complement_mean A B hA hB G]
  dsimp only [f,g]
  ring

/-- Distinct bidegrees are still orthogonal after summing the two
disjoint rows and subtracting the mean given their aggregate. -/
theorem frozen_split_centered_pairing_zero {n m k l i j i' j' : ℕ}
    (hk : k+k ≤ n) (hl : l+l ≤ m) (F G : Row n → Row m → ℝ)
    (hF₁ : ∀ V ∈ slice m l, Last.Level (univ : Row n) k i (fun U => F U V))
    (hF₂ : ∀ U ∈ slice n k, Last.Level (univ : Row m) l j (F U))
    (hG₁ : ∀ V ∈ slice m l, Last.Level (univ : Row n) k i' (fun U => G U V))
    (hG₂ : ∀ U ∈ slice n k, Last.Level (univ : Row m) l j' (G U))
    (h : i ≠ i' ∨ j ≠ j') :
    (𝔼 A ∈ slice n (k+k), 𝔼 B ∈ slice m (l+l),
      𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l,
        frozenSplitCentered k l F A B U V*frozenSplitCentered k l G A B U V) = 0 := by
  have hBase := product_slice_degree_pairing_zero F G hF₁ hF₂ hG₁ hG₂ h
  have hBase' := product_slice_degree_pairing_zero G F hG₁ hG₂ hF₁ hF₂
    (h.imp Ne.symm Ne.symm)
  have hFirst := split_product_first_marginal hk hl (fun U V => F U V*G U V)
  have hSecond :
      (𝔼 A ∈ slice n (k+k), 𝔼 B ∈ slice m (l+l), 𝔼 U ∈ A.powersetCard k,
        𝔼 V ∈ B.powersetCard l, F (A \ U) (B \ V)*G (A \ U) (B \ V)) = 0 :=
    (expect_congr rfl (fun A hA => expect_congr rfl (fun B hB =>
      split_product_complement_mean A B (mem_powersetCard.mp hA).2
        (mem_powersetCard.mp hB).2 (fun U V => F U V*G U V)))).trans (hFirst.trans hBase)
  rw [expect_congr (s := slice n (k+k)) rfl (fun A hA =>
    expect_congr (s := slice m (l+l)) rfl (fun B hB =>
    split_product_center_covariance A B (mem_powersetCard.mp hA).2
      (mem_powersetCard.mp hB).2 F G))]
  simp only [expect_add_distrib,expect_sub_distrib,← mul_expect,hFirst,hBase,hSecond,
    split_product_cross_pairing hk hl F G hG₁ hG₂,
    split_product_cross_pairing hk hl G F hF₁ hF₂,hBase',
    frozen_split_inclusion_pairing_zero hk hl F G hF₁ hF₂ hG₁ hG₂ h,
    mul_zero,add_zero,sub_zero]

end WindowRanks
