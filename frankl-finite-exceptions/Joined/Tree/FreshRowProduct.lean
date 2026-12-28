module

public import Joined.Tree.FreshRow

@[expose] public section

universe u v

open Finset Last.Lev
open scoped BigOperators

namespace WindowTree

variable {α : Type u} [decAlpha : DecidableEq α] {β : Type v} [decBeta : DecidableEq β]

omit decAlpha in
private theorem uniform_avoidance_swap (I : Finset α) (J : Finset β)
    (k l : ℕ) (Y : Finset β) (f : Finset α → Finset β → ℝ) :
    (𝔼 X ∈ I.powersetCard k, Last.disMean J l (f X) Y) =
      Last.disMean J l (fun W => 𝔼 X ∈ I.powersetCard k, f X W) Y := by
  simp only [Last.disMean_eq, dis_apply]
  rw [expect_comm]

private theorem bounded_expect_abs {γ : Type*} (S : Finset γ) (hS : S.Nonempty)
    (f : γ → ℝ) (hf : ∀ x ∈ S, |f x| ≤ 1) :
    |𝔼 x ∈ S, f x| ≤ 1 := by
  apply abs_le.mpr
  constructor
  · rw [← expect_const hS (-1 : ℝ)]
    exact expect_le_expect fun x hx => (abs_le.mp (hf x hx)).1
  · rw [← expect_const hS (1 : ℝ)]
    exact expect_le_expect fun x hx => (abs_le.mp (hf x hx)).2

/-- Two independent used sets in the complements of the present row
change the average of the next bounded test in squared L² by at most
twice the sum of the two one-part coefficients. -/
theorem fresh_avoidance_product_square
    (I : Finset α) (J : Finset β) (a k b l : ℕ)
    (ha : a < I.card) (hk : k < I.card) (hfitI : a+k ≤ I.card)
    (hb : b < J.card) (hl : l < J.card) (hfitJ : b+l ≤ J.card)
    (f : Finset α → Finset β → ℝ)
    (hbound : ∀ X ∈ I.powersetCard k, ∀ Y ∈ J.powersetCard l, |f X Y| ≤ 1) :
    (𝔼 V ∈ J.powersetCard b, 𝔼 U ∈ I.powersetCard a,
      (Last.disMean I k (fun X => Last.disMean J l (f X) V) U -
        (𝔼 Y ∈ J.powersetCard l, 𝔼 X ∈ I.powersetCard k, f X Y))^2) ≤
      2*(((a : ℝ)/(I.card-k : ℕ))*((k : ℝ)/(I.card-a : ℕ)) +
        ((b : ℝ)/(J.card-l : ℕ))*((l : ℝ)/(J.card-b : ℕ))) := by
  let R₁ := ((a : ℝ)/(I.card-k : ℕ))*((k : ℝ)/(I.card-a : ℕ))
  let R₂ := ((b : ℝ)/(J.card-l : ℕ))*((l : ℝ)/(J.card-b : ℕ))
  let G := fun Y => (𝔼 X ∈ I.powersetCard k, f X Y)
  let m := 𝔼 Y ∈ J.powersetCard l, G Y
  let F := fun V X => Last.disMean J l (f X) V
  let p := fun V U => Last.disMean I k (F V) U - Last.disMean J l G V
  let q := fun V => Last.disMean J l G V - m
  have hG (Y : Finset β) (hY : Y ∈ J.powersetCard l) : |G Y| ≤ 1 :=
    bounded_expect_abs _ (powersetCard_nonempty.mpr hk.le) _ (fun X hX => hbound X hX Y hY)
  have hp (V : Finset β) (hV : V ∈ J.powersetCard b) :
      (𝔼 U ∈ I.powersetCard a, (p V U)^2) ≤ R₁ := by
    have hf (X : Finset α) (hX : X ∈ I.powersetCard k) : |F V X| ≤ 1 := by
      simp only [F, Last.disMean_eq, dis_apply]
      have hcard : l ≤ (J \ V).card := by rw [card_out hV]; omega
      exact bounded_expect_abs _ (powersetCard_nonempty.mpr hcard) _
        (fun Y hY => hbound X hX Y (powersetCard_mono sdiff_subset hY))
    have h := fresh_avoidance_square I a k ha hk hfitI (F V) hf
    simpa only [ms_apply, p, R₁, F, G, uniform_avoidance_swap I J k l V f] using h
  have hq : (𝔼 V ∈ J.powersetCard b, (q V)^2) ≤ R₂ :=
    fresh_avoidance_square J b l hb hl hfitJ G hG
  calc
    _ ≤ 𝔼 V ∈ J.powersetCard b, 𝔼 U ∈ I.powersetCard a, 2*((p V U)^2+(q V)^2) := by
      refine expect_le_expect fun V _ => expect_le_expect fun U _ => ?_
      dsimp [p,q,F,m,G]
      nlinarith [sq_nonneg (Last.disMean I k (F V) U - 2*Last.disMean J l G V + m)]
    _ = 2*((𝔼 V ∈ J.powersetCard b, 𝔼 U ∈ I.powersetCard a, (p V U)^2) +
          (𝔼 V ∈ J.powersetCard b, (q V)^2)) := by
      simp_rw [← mul_expect, expect_add_distrib, expect_const (powersetCard_nonempty.mpr ha.le)]
    _ ≤ 2*(R₁+R₂) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine add_le_add ((expect_le_expect hp).trans_eq ?_) hq
      exact expect_const (powersetCard_nonempty.mpr hb.le) _

end WindowTree
