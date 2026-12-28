module

public import Joined.FrozenSplitCenteredOrthogonality
public import Joined.FrozenSplitVarianceRetention
public import Joined.ProductSliceDegrees

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

set_option maxHeartbeats 1000000

private noncomputable def splitExpectation {n m : ℕ} (k l : ℕ)
    (f : Row n → Row m → Row n → Row m → ℝ) : ℝ :=
  𝔼 A ∈ slice n (k+k), 𝔼 B ∈ slice m (l+l),
    𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, f A B U V

private theorem split_expect_sum {n m : ℕ} (k l : ℕ) {ι : Type*} (J : Finset ι)
    (f : ι → Row n → Row m → Row n → Row m → ℝ) :
    splitExpectation k l (fun A B U V => ∑ p ∈ J, f p A B U V) =
    ∑ p ∈ J, splitExpectation k l (f p) := by
  simp only [splitExpectation,expect_sum_comm]

private theorem split_expect_congr {n m k l : ℕ} {f g : Row n → Row m → Row n → Row m → ℝ}
    (h : ∀ A ∈ slice n (k+k), ∀ B ∈ slice m (l+l), ∀ U ∈ A.powersetCard k,
      ∀ V ∈ B.powersetCard l, f A B U V = g A B U V) :
    splitExpectation k l f = splitExpectation k l g := by
  unfold splitExpectation
  exact expect_congr rfl (fun A hA => expect_congr rfl (fun B hB =>
    expect_congr rfl (fun U hU => expect_congr rfl (h A hA B hB U hU))))

/-- On the actual central split, the centered-sum variance is the sum
of the separate centered-sum variances of the pure bidegrees. -/
theorem frozen_split_centered_variance_sum {n m k l : ℕ} (hk : k+k ≤ n) (hl : l+l ≤ m)
    (F : Row n → Row m → ℝ) (G : ℕ × ℕ → Row n → Row m → ℝ) (J : Finset (ℕ × ℕ))
    (hG₁ : ∀ p ∈ J, ∀ V ∈ slice m l, Last.Level (univ : Row n) k p.1 (fun U => G p U V))
    (hG₂ : ∀ p ∈ J, ∀ U ∈ slice n k, Last.Level (univ : Row m) l p.2 (G p U))
    (hF : ∀ U ∈ slice n k, ∀ V ∈ slice m l, F U V = ∑ p ∈ J, G p U V) :
    (𝔼 A ∈ slice n (k+k), 𝔼 B ∈ slice m (l+l),
      𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, (frozenSplitCentered k l F A B U V)^2) =
    ∑ p ∈ J, 𝔼 A ∈ slice n (k+k), 𝔼 B ∈ slice m (l+l),
      𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l,
        (frozenSplitCentered k l (G p) A B U V)^2 := by
  classical
  have hCentered (A : Row n) (hA : A ∈ slice n (k+k)) (B : Row m) (hB : B ∈ slice m (l+l))
      (U : Row n) (hU : U ∈ A.powersetCard k) (V : Row m) (hV : V ∈ B.powersetCard l) :
      frozenSplitCentered k l F A B U V = ∑ p ∈ J, frozenSplitCentered k l (G p) A B U V := by
    have hU' : U ∈ slice n k := mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hU).2⟩
    have hV' : V ∈ slice m l := mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hV).2⟩
    have hAc : A \ U ∈ slice n k := by
      refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
      rw [card_sdiff_of_subset (mem_powersetCard.mp hU).1,(mem_powersetCard.mp hA).2,
        (mem_powersetCard.mp hU).2,Nat.add_sub_cancel]
    have hBc : B \ V ∈ slice m l := by
      refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
      rw [card_sdiff_of_subset (mem_powersetCard.mp hV).1,(mem_powersetCard.mp hB).2,
        (mem_powersetCard.mp hV).2,Nat.add_sub_cancel]
    have hMean := expect_congr (s := A.powersetCard k) rfl (fun U' hU' =>
      expect_congr (s := B.powersetCard l) rfl (fun V' hV' =>
        hF U' (mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hU').2⟩)
          V' (mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hV').2⟩)))
    simp only [frozenSplitCentered,hF _ hU' _ hV',hF _ hAc _ hBc,hMean,expect_sum_comm,
      sum_sub_distrib,sum_add_distrib,mul_sum]
  let C (p : ℕ × ℕ) := frozenSplitCentered k l (G p)
  change splitExpectation k l (fun A B U V => (frozenSplitCentered k l F A B U V)^2) =
    ∑ p ∈ J, splitExpectation k l (fun A B U V => (C p A B U V)^2)
  have hTerm (A : Row n) (hA : A ∈ slice n (k+k)) (B : Row m) (hB : B ∈ slice m (l+l))
      (U : Row n) (hU : U ∈ A.powersetCard k) (V : Row m) (hV : V ∈ B.powersetCard l) :
      (frozenSplitCentered k l F A B U V)^2 =
      ∑ p ∈ J, ∑ q ∈ J, C p A B U V*C q A B U V := by
    rw [hCentered A hA B hB U hU V hV,pow_two,sum_mul]
    exact sum_congr rfl (fun p _ => mul_sum _ _ _)
  rw [split_expect_congr hTerm,split_expect_sum]
  simp only [split_expect_sum,pow_two]
  apply sum_congr rfl
  intro p hp
  refine sum_eq_single_of_mem p hp ?_
  intro q hq hqp
  have h : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra! he
    exact hqp (Prod.ext he.1.symm he.2.symm)
  exact frozen_split_centered_pairing_zero hk hl (G p) (G q) (hG₁ p hp) (hG₂ p hp)
    (hG₁ q hq) (hG₂ q hq) h

/-- The actual centered sum of the two disjoint rows controls the
energy in all total degrees two and higher. -/
theorem frozen_split_controls_high_degrees {n m k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hn : 9*k ≤ n) (hm : 9*l ≤ m) (F : Row n → Row m → ℝ) :
    let J := range (k+1) ×ˢ range (l+1)
    ∃ G : ℕ × ℕ → Row n → Row m → ℝ,
      (∀ p V, Last.Level (univ : Row n) k p.1 (fun U => G p U V)) ∧
      (∀ p U, Last.Level (univ : Row m) l p.2 (G p U)) ∧
      (∀ U ∈ slice n k, ∀ V ∈ slice m l, F U V = ∑ p ∈ J, G p U V) ∧
      (1/2 : ℝ)*(∑ p ∈ J.filter (fun p => 2 ≤ p.1+p.2),
        𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, (G p U V)^2) ≤
      (𝔼 A ∈ slice n (k+k), 𝔼 B ∈ slice m (l+l),
        𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l,
          (frozenSplitCentered k l F A B U V)^2) := by
  intro J
  obtain ⟨D,hD₁,hD₂,hF⟩ := product_slice_bidegree_decomposition (k := k) (l := l) F
  let G (p : ℕ × ℕ) := D p.1 p.2
  have hG₁ (p : ℕ × ℕ) (V : Row m) := hD₁ p.1 p.2 V
  have hG₂ (p : ℕ × ℕ) (U : Row n) := hD₂ p.1 p.2 U
  have hRec (U : Row n) (hU : U ∈ slice n k) (V : Row m) (hV : V ∈ slice m l) :
      F U V = ∑ p ∈ J, G p U V := by
    rw [hF U hU V hV,show J = range (k+1) ×ˢ range (l+1) from rfl,sum_product]
  refine ⟨G,hG₁,hG₂,hRec,?_⟩
  rw [frozen_split_centered_variance_sum (by omega) (by omega) F G J
    (fun p _ V _ => hG₁ p V) (fun p _ U _ => hG₂ p U) hRec,mul_sum]
  refine (sum_le_sum (fun p hp => ?_)).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
      expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
        expect_nonneg fun _ _ => sq_nonneg _))
  exact frozen_split_high_bidegree_retains_variance hk hl hn hm (mem_filter.mp hp).2
    (G p) (fun V _ => hG₁ p V) (fun U _ => hG₂ p U)

end WindowRanks
