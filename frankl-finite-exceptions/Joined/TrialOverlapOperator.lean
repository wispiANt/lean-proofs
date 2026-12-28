module

public import Joined.OverlapTwo
public import Joined.TrialSplitDrift

@[expose] public section

open Finset Last.Lev
open scoped BigOperators

namespace Window.Pairs

private theorem disjoint_l2_contraction {β : Type*} [DecidableEq β]
    (J : Finset β) (c d : ℕ) (hc : 0 < c) (hd : 0 < d)
    (hJ : c + d ≤ J.card) (f : Finset β → ℝ) :
    ms J c (dis J d f) ≤ ms J d f := by
  have hratio (m n : ℕ) (hmn : m + n ≤ J.card) (hn : 0 < n) (j : ℕ) :
      cf J.card m n j ≤ 1 := by
    have hsub : 0 < ((J.card - m : ℕ) : ℝ) := by exact_mod_cast (show 0 < J.card - m by omega)
    have hdiv : (n : ℝ) / (J.card - m : ℕ) ≤ 1 :=
      (div_le_one hsub).2 (by exact_mod_cast (show n ≤ J.card - m by omega))
    exact (cf_le hmn (by omega)).trans
      (pow_le_one₀ (by positivity) hdiv)
  rw [ms_dis hJ, ms_split f]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro j _
  have hs : tsq d c J.card j ≤ 1 := by
    unfold tsq
    simpa using mul_le_mul (hratio d c (by omega) hc j)
      (hratio c d hJ hd j) (cf_nonneg _ _ _ _) zero_le_one
  exact mul_le_of_le_one_left (by positivity) hs

/-- One common label in the first part and disjointness in the second.
The two-part L² bound has the same constant as the first-part overlap
operator because the second-part disjoint averaging is a contraction. -/
theorem trial_two_part_overlap_operator {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (J : Finset β) (a b c d : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hsize : (a : ℝ) + b ≤ (4 / 5 : ℝ) * I.card)
    (hab : (a : ℝ) ≤ 6 * b) (hba : (b : ℝ) ≤ 6 * a)
    (hc : 0 < c) (hd : 0 < d) (hJ : c + d ≤ J.card) (g : Finset α → Finset β → ℝ) :
    let one₁ (X : Finset α) := (powersetCard b I).filter (fun Y => (X ∩ Y).card = 1)
    let dis₁ (X : Finset α) := powersetCard b (I \ X)
    let dis₂ (U : Finset β) := powersetCard d (J \ U)
    (𝔼 X ∈ powersetCard a I, 𝔼 U ∈ powersetCard c J,
      ((𝔼 Y ∈ one₁ X, 𝔼 V ∈ dis₂ U, g Y V) -
        (𝔼 Y ∈ dis₁ X, 𝔼 V ∈ dis₂ U, g Y V)) ^ 2) ≤
      (200 / ((a : ℝ) + b)) ^ 2 *
        (𝔼 Y ∈ powersetCard b I, 𝔼 V ∈ powersetCard d J, g Y V ^ 2) := by
  intro one₁ dis₁ dis₂
  let Δ (X : Finset α) (V : Finset β) :=
    (𝔼 Y ∈ one₁ X, g Y V) - (𝔼 Y ∈ dis₁ X, g Y V)
  have hcomm (X : Finset α) (U : Finset β) :
      ((𝔼 Y ∈ one₁ X, 𝔼 V ∈ dis₂ U, g Y V) -
        (𝔼 Y ∈ dis₁ X, 𝔼 V ∈ dis₂ U, g Y V)) =
        𝔼 V ∈ dis₂ U, Δ X V := by
    rw [expect_comm (one₁ X) (dis₂ U), expect_comm (dis₁ X) (dis₂ U)]
    exact (expect_sub_distrib _ _ _).symm
  calc
    _ = 𝔼 X ∈ powersetCard a I, 𝔼 U ∈ powersetCard c J,
        (𝔼 V ∈ dis₂ U, Δ X V) ^ 2 :=
      expect_congr rfl fun X _ => expect_congr rfl fun U _ => by rw [hcomm]
    _ ≤ 𝔼 X ∈ powersetCard a I, 𝔼 V ∈ powersetCard d J, Δ X V ^ 2 := by
      exact expect_le_expect fun X _ => disjoint_l2_contraction J c d hc hd hJ (Δ X)
    _ = 𝔼 V ∈ powersetCard d J, 𝔼 X ∈ powersetCard a I, Δ X V ^ 2 :=
      expect_comm _ _ _
    _ ≤ 𝔼 V ∈ powersetCard d J, (200 / ((a : ℝ) + b)) ^ 2 *
        (𝔼 Y ∈ powersetCard b I, g Y V ^ 2) := by
      exact expect_le_expect fun V _ =>
        WindowSlices.overlap_operator_two ha hb hsize hab hba (fun Y => g Y V)
    _ = _ := by rw [← mul_expect, expect_comm (powersetCard d J) (powersetCard b I)]

/-- Bilinear form of the two-part overlap estimate for tests of
both parts of each row. The two squared test norms retain their full
product, including when the tests are signed. -/
theorem trial_two_part_overlap_product {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (J : Finset β) (a b c d : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hsize : (a : ℝ) + b ≤ (4 / 5 : ℝ) * I.card)
    (hab : (a : ℝ) ≤ 6 * b) (hba : (b : ℝ) ≤ 6 * a)
    (hc : 0 < c) (hd : 0 < d) (hJ : c + d ≤ J.card)
    (f g : Finset α → Finset β → ℝ) :
    let one₁ (X : Finset α) := (powersetCard b I).filter (fun Y => (X ∩ Y).card = 1)
    let dis₁ (X : Finset α) := powersetCard b (I \ X)
    let dis₂ (U : Finset β) := powersetCard d (J \ U)
    ((𝔼 X ∈ powersetCard a I, 𝔼 U ∈ powersetCard c J,
      𝔼 Y ∈ one₁ X, 𝔼 V ∈ dis₂ U, f X U * g Y V) -
      (𝔼 X ∈ powersetCard a I, 𝔼 U ∈ powersetCard c J,
      𝔼 Y ∈ dis₁ X, 𝔼 V ∈ dis₂ U, f X U * g Y V)) ^ 2 ≤
      (200 / ((a : ℝ) + b)) ^ 2 *
        (𝔼 X ∈ powersetCard a I, 𝔼 U ∈ powersetCard c J, f X U ^ 2) *
        (𝔼 Y ∈ powersetCard b I, 𝔼 V ∈ powersetCard d J, g Y V ^ 2) := by
  intro one₁ dis₁ dis₂
  let Δ (X : Finset α) (U : Finset β) :=
    (𝔼 Y ∈ one₁ X, 𝔼 V ∈ dis₂ U, g Y V) -
      (𝔼 Y ∈ dis₁ X, 𝔼 V ∈ dis₂ U, g Y V)
  rw [← expect_sub_distrib]
  simp only [← expect_sub_distrib, ← mul_expect, ← mul_sub]
  change (𝔼 X ∈ powersetCard a I, 𝔼 U ∈ powersetCard c J, f X U * Δ X U) ^ 2 ≤ _
  refine (trial_nested_expect_cauchy (powersetCard a I) (fun _ => powersetCard c J) f Δ).trans ?_
  have h := trial_two_part_overlap_operator I J a b c d ha hb hsize hab hba hc hd hJ g
  have hf : 0 ≤ (𝔼 X ∈ powersetCard a I, 𝔼 U ∈ powersetCard c J, f X U ^ 2) :=
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _
  simpa only [Δ, one₁, dis₁, dis₂, mul_left_comm, mul_assoc] using
    mul_le_mul_of_nonneg_left h hf

end Window.Pairs
