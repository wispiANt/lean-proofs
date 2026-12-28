module

public import Joined.FirstStopUnusedPopulation
public import Joined.FrozenSplitProductLaw

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

set_option maxHeartbeats 600000

private theorem expected_sqrt_le_sqrt_expect {Ω : Type*} (S : Finset Ω) (hS : S.Nonempty)
    (f : Ω → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x) :
    (𝔼 x ∈ S, Real.sqrt (f x)) ≤ Real.sqrt (𝔼 x ∈ S, f x) := by
  have H := expect_mul_sq_le_sq_mul_sq S (fun x => Real.sqrt (f x)) (fun _ => 1)
  simp only [mul_one,one_pow,expect_const hS] at H
  rw [expect_congr rfl (fun x hx => Real.sq_sqrt (hf x hx))] at H
  exact (sq_le_sq₀ (expect_nonneg (fun _ _ => Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
    (by rw [Real.sq_sqrt (expect_nonneg hf)]; exact H)

/-- The next-label replacement loss averaged over the actual disjoint
draw uses only one square-root term. The replaced loss disintegrates
as the uniform split of the same aggregate. -/
theorem first_stop_replacement_disintegrated {n m k l k' l' : ℕ}
    (hk : 2 ≤ k') (hI : k+k' ≤ n) (hO : l+l' ≤ m)
    (v : Row n → Row m → Fin n → ℝ) (d : Row n → Row m → Row n → Row m → ℝ)
    (hv : ∀ U ∈ slice n k, ∀ V ∈ slice m l, ∀ x ∈ Uᶜ, v U V x ∈ Set.Icc 0 1)
    (hd : ∀ U V Y Z, d U V Y Z ∈ Set.Icc 0 1) :
    let E := 𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l,
      (𝔼 x ∈ Uᶜ, v U V x)*
        (𝔼 Y ∈ Uᶜ.powersetCard k', 𝔼 Z ∈ Vᶜ.powersetCard l', d U V Y Z)
    let D := 𝔼 A ∈ slice n (k+k'), 𝔼 B ∈ slice m (l+l'),
      𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l,
        (𝔼 x ∈ A \ U, v U V x)*d U V (A \ U) (B \ V)
    0 ≤ E ∧ E ≤ D+Real.sqrt E/Real.sqrt (k' : ℝ) := by
  intro E D
  let e (U : Row n) (V : Row m) :=
    (𝔼 x ∈ Uᶜ, v U V x)*
      (𝔼 Y ∈ Uᶜ.powersetCard k', 𝔼 Z ∈ Vᶜ.powersetCard l', d U V Y Z)
  let r (U : Row n) (V : Row m) :=
    𝔼 Y ∈ Uᶜ.powersetCard k', 𝔼 Z ∈ Vᶜ.powersetCard l',
      (𝔼 x ∈ Y, v U V x)*d U V Y Z
  have hNonneg (U : Row n) (hU : U ∈ slice n k) (V : Row m) (hV : V ∈ slice m l) :
      0 ≤ e U V := mul_nonneg (expect_nonneg fun x hx => (hv U hU V hV x hx).1)
        (expect_nonneg fun Y _ => expect_nonneg fun Z _ => (hd U V Y Z).1)
  refine ⟨expect_nonneg (fun U hU => expect_nonneg (hNonneg U hU)),?_⟩
  have hPoint (U : Row n) (hU : U ∈ slice n k) (V : Row m) (hV : V ∈ slice m l) :
      e U V ≤ r U V+Real.sqrt (e U V)/Real.sqrt (k' : ℝ) := by
    have hFit : k' ≤ Uᶜ.card := by
      rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp hU).2]
      omega
    have hNZ : (Vᶜ.powersetCard l').Nonempty := by
      rw [powersetCard_nonempty,card_compl,Fintype.card_fin,(mem_powersetCard.mp hV).2]
      omega
    have hTest (Y : Row n) :
        (𝔼 Z ∈ Vᶜ.powersetCard l', d U V Y Z) ∈ Set.Icc 0 1 :=
      ⟨expect_nonneg fun Z _ => (hd U V Y Z).1,
        (expect_le_expect fun Z _ => (hd U V Y Z).2).trans_eq (expect_const hNZ _)⟩
    have H := first_stop_unused_population_replacement Uᶜ hk hFit (v U V) (hv U hU V hV)
      (fun Y => 𝔼 Z ∈ Vᶜ.powersetCard l', d U V Y Z) hTest
    dsimp only at H
    simpa only [e,r,mul_expect] using H
  have hAvg := expect_le_expect (s := slice n k) (fun U hU =>
    expect_le_expect (s := slice m l) (hPoint U hU))
  simp only [expect_add_distrib,← expect_div] at hAvg
  change E ≤ _ at hAvg
  have hr : (𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, r U V) = D :=
    disjoint_product_union_disintegration (fun U V Y Z => (𝔼 x ∈ Y, v U V x)*d U V Y Z)
  rw [hr] at hAvg
  have hRoot : (𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, Real.sqrt (e U V)) ≤ Real.sqrt E := by
    change _ ≤ Real.sqrt (𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, e U V)
    rw [← expect_product (slice n k) (slice m l) (fun z => Real.sqrt (e z.1 z.2)),
      ← expect_product (slice n k) (slice m l) (fun z => e z.1 z.2)]
    have hS : (slice n k ×ˢ slice m l).Nonempty :=
      nonempty_product.mpr
        ⟨powersetCard_nonempty.mpr (by simpa using (show k ≤ n by omega)),
          powersetCard_nonempty.mpr (by simpa using (show l ≤ m by omega))⟩
    exact expected_sqrt_le_sqrt_expect _ hS (fun p => e p.1 p.2) (fun p hp =>
      hNonneg p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2)
  exact hAvg.trans (add_le_add (le_refl D) (div_le_div_of_nonneg_right hRoot (Real.sqrt_nonneg _)))

end WindowRanks
