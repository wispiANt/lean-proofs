module

public import Joined.PartitionPinnedLinks
public import Joined.PartitionProductLinear

@[expose] public section

open Finset LastStretch
open scoped BigOperators

namespace WindowCompare

/-- An estimate under the uniform law conditioned on avoiding a label can
be transferred to the corresponding masked estimate under the full law. -/
theorem partition_masked_average {V : Finset ℕ} {k y : ℕ} (hy : y ∈ V)
    (hk : k ≤ (V.erase y).card) (F : Finset ℕ → ℝ) :
    avg V k (fun A => if y ∈ A then 0 else F A) =
      (1-(k : ℝ)/V.card) * avg (V.erase y) k F := by
  rcases Nat.eq_zero_or_pos k with rfl | hk₀
  · simp [avg_zero]
  have hV := hk.trans (card_le_card (erase_subset y V))
  have hs := avg_split (a := k-1) hy (show k-1+1 ≤ V.card by rwa [Nat.sub_add_cancel hk₀])
    (fun A => if y ∈ A then 0 else F A)
  rw [Nat.sub_add_cancel hk₀, Nat.cast_sub hk₀, Nat.cast_one, sub_add_cancel] at hs
  have he : avg (V.erase y) k (fun A => if y ∈ A then 0 else F A) = avg (V.erase y) k F :=
    avg_congr fun A hA _ => ite_eq_right (fun h => (mem_erase.mp (hA h)).1 rfl)
  have hz : avg (V.erase y) (k-1) (fun _ => (0 : ℝ)) = 0 := by simp [avg]
  rw [he] at hs
  simpa only [mem_insert_self, ite_true, hz, mul_zero, zero_add] using hs

theorem partition_masked_product_average {V W : Finset ℕ} {k l y : ℕ} (hy : y ∈ V)
    (hk : k ≤ (V.erase y).card) (F : Finset ℕ → Finset ℕ → ℝ) :
    partitionMean V W k l (fun A B => if y ∈ A then 0 else F A B) =
      (1-(k : ℝ)/V.card) * partitionMean (V.erase y) W k l F := by
  unfold partitionMean
  rw [avg_congr (g := fun A => if y ∈ A then 0 else avg W l (F A))]
  · exact partition_masked_average hy hk _
  · intro A _ _
    by_cases hh : y ∈ A <;> simp [hh, avg]

theorem partition_link_variance {V W : Finset ℕ} {h k l a b c d : ℕ}
    (hh : 4 ≤ h) (hk : 0 < k) (hl : 0 < l)
    (ha : a ≤ k) (hb : b ≤ k) (hc : c ≤ l) (hd : d ≤ l)
    (hV : h*k-2 ≤ V.card) (hW : h*l-2 ≤ W.card)
    (F : Finset ℕ → Finset ℕ → ℝ) (hF₀ : ∀ A B, 0 ≤ F A B) (hF₁ : ∀ A B, F A B ≤ 1) :
    ((h : ℝ)-3)^2 * partitionMean V W b d (fun B D =>
      (partitionMean (sdiff V B) (sdiff W D) a c F - partitionMean V W a c F)^2) ≤
      4 * partitionMean V W a c F := by
  obtain ⟨h₁,h₂,h₃⟩ := partition_pinned_scale hh hk ha hb hV
  obtain ⟨h₄,h₅,h₆⟩ := partition_pinned_scale hh hl hc hd hW
  exact partition_product_deviation h₁ h₂ h₄ h₅ h₃ h₆ F hF₀ hF₁

theorem partition_link_density_after_survival {V W : Finset ℕ} {h k l y : ℕ}
    (hV : V.card = h*k) (hW : W.card = h*l) (hh : 4 ≤ h) (hk : 0 < k) (hl : 0 < l)
    (hy : y ∈ V) (F : Finset ℕ → Finset ℕ → ℝ)
    (hF₀ : ∀ A B, 0 ≤ F A B) (hF₁ : ∀ A B, F A B ≤ 1) :
    let b := avg (V.erase y) (k-1) (fun A => avg W l (F (insert y A)))
    let φ (P Q : Finset ℕ) :=
      avg (sdiff (V.erase y) P) (k-1) (fun A => avg (sdiff W Q) l (F (insert y A)))
    ((h : ℝ)-3)^2 * partitionMean V W k l (fun P Q =>
      if y ∈ P then 0 else (φ P Q - b)^2) ≤ 4*b := by
  have hv : k ≤ (V.erase y).card := by
    have hmul := Nat.mul_le_mul_right k hh
    rw [card_erase_of_mem hy, hV]
    omega
  have hV' : h*k-2 ≤ (V.erase y).card := by rw [card_erase_of_mem hy, hV]; omega
  have hμ := partition_link_variance hh hk hl (Nat.sub_le k 1) (le_rfl : k ≤ k)
    (le_rfl : l ≤ l) (le_rfl : l ≤ l) hV' (by omega : h*l-2 ≤ W.card)
    (fun A B => F (insert y A) B) (fun A B => hF₀ _ B) (fun A B => hF₁ _ B)
  dsimp only
  rw [partition_masked_product_average hy hv]
  have hcoef : 1-(k : ℝ)/V.card ≤ 1 := by
    linarith [show (0 : ℝ) ≤ (k : ℝ) / V.card by positivity]
  change _ * ((1-(k : ℝ)/V.card) * partitionMean (V.erase y) W k l (fun P Q =>
      (partitionMean (sdiff (V.erase y) P) (sdiff W Q) (k-1) l (fun A B => F (insert y A) B) -
       partitionMean (V.erase y) W (k-1) l (fun A B => F (insert y A) B))^2)) ≤ _
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hμ
  apply mul_le_of_le_one_left _ hcoef
  exact partitionMean_nonneg (fun _ _ => sq_nonneg _)

end WindowCompare
