module

public import Joined.FrozenProductInclusion

@[expose] public section

open Finset Window Last.Lev
open scoped BigOperators InnerProductSpace

namespace WindowRanks

private theorem slice_inner_zero_of_level_ne {n k i j : ℕ} (hij : i ≠ j)
    (f g : Row n → ℝ)
    (hf : res (univ : Row n) k f ∈ Last.Lev.L (univ : Row n) k i)
    (hg : res (univ : Row n) k g ∈ Last.Lev.L (univ : Row n) k j) :
    (𝔼 X ∈ slice n k, f X*g X) = 0 := by
  have h := L_orth hij hf hg
  rw [inner_res] at h
  rw [expect_eq_sum_div_card]
  change (∑ x ∈ (univ : Row n).powersetCard k, f x*g x) = 0 at h
  rw [show slice n k = (univ : Row n).powersetCard k from rfl,h,zero_div]

/-- Two unequal observed bidegrees are orthogonal on the actual
product slice. -/
theorem product_slice_degree_pairing_zero {n m k l i j i' j' : ℕ}
    (F G : Row n → Row m → ℝ)
    (hF₁ : ∀ V ∈ slice m l, Last.Level (univ : Row n) k i (fun U => F U V))
    (hF₂ : ∀ U ∈ slice n k, Last.Level (univ : Row m) l j (F U))
    (hG₁ : ∀ V ∈ slice m l, Last.Level (univ : Row n) k i' (fun U => G U V))
    (hG₂ : ∀ U ∈ slice n k, Last.Level (univ : Row m) l j' (G U))
    (h : i ≠ i' ∨ j ≠ j') :
    (𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, F U V*G U V) = 0 := by
  rcases h with h | h
  · rw [expect_comm]
    exact expect_eq_zero (fun V hV =>
      slice_inner_zero_of_level_ne h _ _ (level_mem (hF₁ V hV)) (level_mem (hG₁ V hV)))
  · exact expect_eq_zero (fun U hU =>
      slice_inner_zero_of_level_ne h _ _ (level_mem (hF₂ U hU)) (level_mem (hG₂ U hU)))

/-- Conditional inclusion into a fixed-size aggregate preserves
orthogonality of different bidegrees. -/
theorem frozen_split_inclusion_pairing_zero {n m k l i j i' j' : ℕ}
    (hk : k+k ≤ n) (hl : l+l ≤ m) (F G : Row n → Row m → ℝ)
    (hF₁ : ∀ V ∈ slice m l, Last.Level (univ : Row n) k i (fun U => F U V))
    (hF₂ : ∀ U ∈ slice n k, Last.Level (univ : Row m) l j (F U))
    (hG₁ : ∀ V ∈ slice m l, Last.Level (univ : Row n) k i' (fun U => G U V))
    (hG₂ : ∀ U ∈ slice n k, Last.Level (univ : Row m) l j' (G U))
    (h : i ≠ i' ∨ j ≠ j') :
    (𝔼 A ∈ slice n (k+k), 𝔼 B ∈ slice m (l+l),
      (𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, F U V)*
      (𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, G U V)) = 0 := by
  rcases h with h | h
  · rw [expect_comm]
    apply expect_eq_zero
    intro B _
    let F' (U : Row n) := 𝔼 V ∈ B.powersetCard l, F U V
    let G' (U : Row n) := 𝔼 V ∈ B.powersetCard l, G U V
    have hF' : Last.Level (univ : Row n) k i F' :=
      level_expect_closed (B.powersetCard l) (fun V U => F U V) (fun V hV =>
        hF₁ V (mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hV).2⟩))
    have hG' : Last.Level (univ : Row n) k i' G' :=
      level_expect_closed (B.powersetCard l) (fun V U => G U V) (fun V hV =>
        hG₁ V (mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hV).2⟩))
    exact slice_inner_zero_of_level_ne h _ _
      (WindowSlices.inclusion_preserves_degree (Nat.le_add_right k k) (by simpa using hk) hF')
      (WindowSlices.inclusion_preserves_degree (Nat.le_add_right k k) (by simpa using hk) hG')
  · apply expect_eq_zero
    intro A _
    let F' (V : Row m) := 𝔼 U ∈ A.powersetCard k, F U V
    let G' (V : Row m) := 𝔼 U ∈ A.powersetCard k, G U V
    have hF' : Last.Level (univ : Row m) l j F' :=
      level_expect_closed (A.powersetCard k) F (fun U hU =>
        hF₂ U (mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hU).2⟩))
    have hG' : Last.Level (univ : Row m) l j' G' :=
      level_expect_closed (A.powersetCard k) G (fun U hU =>
        hG₂ U (mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hU).2⟩))
    have H (B : Row m) :
        (𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, F U V) =
        𝔼 V ∈ B.powersetCard l, F' V := expect_comm _ _ _
    have H' (B : Row m) :
        (𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, G U V) =
        𝔼 V ∈ B.powersetCard l, G' V := expect_comm _ _ _
    simp only [H,H']
    exact slice_inner_zero_of_level_ne h _ _
      (WindowSlices.inclusion_preserves_degree (Nat.le_add_right l l) (by simpa using hl) hF')
      (WindowSlices.inclusion_preserves_degree (Nat.le_add_right l l) (by simpa using hl) hG')

end WindowRanks
