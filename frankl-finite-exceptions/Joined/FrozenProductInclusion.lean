module

public import Joined.FrozenSplitProductLaw

@[expose] public section

open Finset Window Last.Lev
open scoped BigOperators

namespace WindowRanks

theorem level_expect_closed {n k j : ℕ} {Y : Type*} (T : Finset Y)
    (f : Y → Row n → ℝ) (hf : ∀ y ∈ T, Last.Level (univ : Row n) k j (f y)) :
    Last.Level (univ : Row n) k j (fun X => 𝔼 y ∈ T, f y X) := by
  classical
  let I : Row n := univ
  let g (X : Row n) := 𝔼 y ∈ T, f y X
  have hRes : res I k g =
      ((T.card : ℝ)⁻¹) • ∑ y ∈ T, res I k (f y) := by
    ext X
    simp only [g,expect_eq_sum_div_card,res_apply,PiLp.smul_apply,WithLp.ofLp_sum,Finset.sum_apply,smul_eq_mul]
    rw [div_eq_mul_inv,mul_comm]
  have hLevel : res I k g ∈ Last.Lev.L I k j := by
    rw [hRes]
    exact (L I k j).smul_mem _ (Submodule.sum_mem _ (fun y hy => level_mem (hf y hy)))
  obtain ⟨⟨w,hw⟩,ho⟩ := mem_level hLevel
  refine ⟨⟨w,fun X hX => (ext_res g hX).symm.trans (hw X hX)⟩,?_⟩
  intro J hJ hJi
  exact (sum_congr rfl (fun X hX => (ext_res g (mem_filter.mp hX).1).symm)).trans (ho J hJ hJi)

/-- Averaging inside a product aggregate retains the squared norm in a
pure bidegree by the product of the two inclusion multipliers. -/
theorem frozen_product_inclusion_multiplier {n m k l i j : ℕ} (hk : k+k ≤ n) (hl : l+l ≤ m)
    (f : Row n → Row m → ℝ)
    (hi : ∀ V ∈ slice m l, Last.Level (univ : Row n) k i (fun U => f U V))
    (hj : ∀ U ∈ slice n k, Last.Level (univ : Row m) l j (f U)) :
    let p := (k.descFactorial i : ℝ)*(n-(k+k)).descFactorial i /
      (((k+k).descFactorial i : ℝ)*(n-k).descFactorial i)
    let q := (l.descFactorial j : ℝ)*(m-(l+l)).descFactorial j /
      (((l+l).descFactorial j : ℝ)*(m-l).descFactorial j)
    (𝔼 A ∈ slice n (k+k), 𝔼 B ∈ slice m (l+l),
      (𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, f U V)^2) =
    p*q*(𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, (f U V)^2) := by
  intro p q
  let g (B : Row m) (U : Row n) := 𝔼 V ∈ B.powersetCard l, f U V
  have hG (B : Row m) : Last.Level (univ : Row n) k i (g B) :=
    level_expect_closed (B.powersetCard l) (fun V U => f U V) (fun V hV =>
      hi V (mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hV).2⟩))
  have hI (B : Row m) :
      (𝔼 A ∈ slice n (k+k), (𝔼 U ∈ A.powersetCard k, g B U)^2) =
        p*(𝔼 U ∈ slice n k, (g B U)^2) := by
    have H := WindowSlices.inclusion_multiplier (I := (univ : Row n))
      (Nat.le_add_right k k) (by simpa using hk) (hG B)
    simpa only [p,ms_apply,WindowSlices.inclusionMean,realExpect,card_univ,Fintype.card_fin,slice] using H
  have hJ (U : Row n) (hU : U ∈ slice n k) :
      (𝔼 B ∈ slice m (l+l), (g B U)^2) =
        q*(𝔼 V ∈ slice m l, (f U V)^2) := by
    have H := WindowSlices.inclusion_multiplier (I := (univ : Row m))
      (Nat.le_add_right l l) (by simpa using hl) (hj U hU)
    simpa only [q,g,ms_apply,WindowSlices.inclusionMean,realExpect,card_univ,Fintype.card_fin,slice] using H
  change (𝔼 A ∈ slice n (k+k), 𝔼 B ∈ slice m (l+l), (𝔼 U ∈ A.powersetCard k, g B U)^2) = _
  rw [expect_comm,expect_congr rfl (fun B _ => hI B),← mul_expect,expect_comm,
    expect_congr rfl hJ,← mul_expect,mul_assoc]

end WindowRanks
