module

public import Joined.PartitionHighSelection
public import Joined.PartitionLinkCap

@[expose] public section

open Finset LastStretch
open scoped BigOperators

namespace WindowCompare

theorem partitionMean_div (V W : Finset ℕ) (k l : ℕ)
    (f : Finset ℕ → Finset ℕ → ℝ) (c : ℝ) :
    partitionMean V W k l (fun A B => f A B / c) = partitionMean V W k l f / c := by
  simp only [div_eq_mul_inv, mul_comm _ (c⁻¹), partitionMean_mul]

theorem partition_masked_error {V W : Finset ℕ} {k l y : ℕ} (hy : y ∈ V)
    (hk : k ≤ (V.erase y).card) (hl : l ≤ W.card)
    (E : Finset ℕ → Finset ℕ → ℝ) (v : ℝ) :
    partitionMean V W k l (fun P Q => if y ∈ P then 1 else (E P Q)^2/v^2) =
      (k : ℝ)/V.card + (1 - (k : ℝ)/V.card) *
        (partitionMean (V.erase y) W k l (fun P Q => (E P Q)^2)/v^2) := by
  have he : (fun P Q => if y ∈ P then 1 else (E P Q)^2/v^2) =
      fun P Q => (if y ∈ P then (1 : ℝ) else 0) + (if y ∈ P then 0 else (E P Q)^2/v^2) := by
    funext P Q
    by_cases h : y ∈ P <;> simp [h]
  rw [he, partitionMean_add, partition_masked_product_average hy hk, partitionMean_div]
  simp only [partitionMean, avg_const hl]
  rw [partition_single_hit hy (hk.trans (card_le_card (erase_subset _ _)))]

theorem partition_high_variance_capped {V W : Finset ℕ} {h k l a b c d : ℕ}
    (hh : 4 ≤ h) (hk : 0 < k) (hl : 0 < l)
    (ha : a ≤ k) (hb : b ≤ k) (hc : c ≤ l) (hd : d ≤ l)
    (hV : h*k-2 ≤ V.card) (hW : h*l-2 ≤ W.card)
    (F : Finset ℕ → Finset ℕ → ℝ) (hF₀ : ∀ A B, 0 ≤ F A B) (hF₁ : ∀ A B, F A B ≤ 1) :
    let μ := partitionMean V W a c F
    (h : ℝ)^2 * partitionMean V W b d (fun A B =>
      (partitionMean (sdiff V A) (sdiff W B) a c F-μ)^2) ≤ 64*μ := by
  let D := partitionMean V W b d (fun A B =>
    (partitionMean (sdiff V A) (sdiff W B) a c F-partitionMean V W a c F)^2)
  have hD : 0 ≤ D := partitionMean_nonneg (fun _ _ => sq_nonneg _)
  have hhR : (4 : ℝ) ≤ h := by exact_mod_cast hh
  have hscale : (h : ℝ)^2 ≤ 16*((h : ℝ)-3)^2 := by
    have he := pow_le_pow_left₀ (by positivity : 0 ≤ (h : ℝ)) (show (h : ℝ) ≤ 4*((h : ℝ)-3) by linarith) 2
    nlinarith
  have hvar := partition_link_variance hh hk hl ha hb hc hd hV hW F hF₀ hF₁
  exact (mul_le_mul_of_nonneg_right hscale hD).trans (by
    change _ * D ≤ _
    change (((h : ℝ) : ℝ)-3)^2 * D ≤ _ at hvar
    nlinarith only [hvar])

end WindowCompare
