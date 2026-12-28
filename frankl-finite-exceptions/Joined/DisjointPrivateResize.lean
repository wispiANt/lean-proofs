module

public import Joined.CentralPairResizeLaw
public import Joined.DisjointRankResize

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- An independent uniform prefix continuation in the two parts. -/
noncomputable def disjointPrefixResize {n m : ℕ} (k l k' l' : ℕ)
    (F : Row n → Row m → ℝ) (U : Row n) (V : Row m) : ℝ :=
  Last.Lev.realExpect (prefixResizeRows k k' U) (fun X =>
    Last.Lev.realExpect (prefixResizeRows l l' V) (fun Y => F X Y))

/-- Averaging over either part of a private continuation contracts
the supremum bound. -/
theorem disjoint_prefix_resize_abs {n m k l k' l' : ℕ} (F : Row n → Row m → ℝ)
    (hF : ∀ U V, |F U V| ≤ 1) (U : Row n) (V : Row m) :
    |disjointPrefixResize k l k' l' F U V| ≤ 1 := by
  unfold disjointPrefixResize
  change |𝔼 X ∈ prefixResizeRows k k' U, 𝔼 Y ∈ prefixResizeRows l l' V, F X Y| ≤ 1
  have h (q : Finset (Row m)) (X : Row n) : |𝔼 Y ∈ q, F X Y| ≤ 1 := by
    by_cases hq : q.Nonempty
    · exact (abs_expect_le _ _).trans (by rw [← expect_const hq (1 : ℝ)]; exact expect_le_expect fun Y _ => hF X Y)
    · simp [not_nonempty_iff_eq_empty.mp hq]
  by_cases hU : (prefixResizeRows k k' U).Nonempty
  · exact (abs_expect_le _ _).trans (by rw [← expect_const hU (1 : ℝ)]; exact expect_le_expect fun X _ => h _ X)
  · simp [not_nonempty_iff_eq_empty.mp hU]

private theorem prefix_resize_of_le {n k d : ℕ} (X : Row n) (hX : X.card = k) (hd : d ≤ k) :
    prefixResizeRows k d X = X.powersetCard d := by
  by_cases he : k ≤ d
  · have : d = k := le_antisymm hd he
    subst d
    rw [prefixResizeRows,if_pos le_rfl]
    ext Y
    simp only [slice,mem_filter,mem_powersetCard,subset_univ,true_and]
    constructor
    · rintro ⟨hY,hXY⟩
      have : X = Y := eq_of_subset_of_card_le hXY (hY.trans hX.symm).le
      subst Y
      exact ⟨Subset.rfl,hX⟩
    · rintro ⟨hYX,hY⟩
      have : Y = X := eq_of_subset_of_card_le hYX (hX.trans hY.symm).le
      subst Y
      exact ⟨hX,Subset.rfl⟩
  · rw [prefixResizeRows,if_neg he]

private theorem disjoint_rank_mean_parts {n m : ℕ} (a b k l : ℕ)
    (F : Row n → Row m → Row n → Row m → ℝ) :
    disjointRankMean a b k l F = disjointRankMean b a l k (fun V U Y X => F U V X Y) := by
  unfold disjointRankMean
  change (𝔼 U ∈ slice n a, 𝔼 V ∈ slice m b, 𝔼 X ∈ Uᶜ.powersetCard k,
    𝔼 Y ∈ Vᶜ.powersetCard l, F U V X Y) =
    𝔼 V ∈ slice m b, 𝔼 U ∈ slice n a, 𝔼 Y ∈ Vᶜ.powersetCard l,
      𝔼 X ∈ Uᶜ.powersetCard k, F U V X Y
  rw [expect_comm (slice n a)]
  exact expect_congr rfl fun V _ => expect_congr rfl fun U _ => expect_comm _ _ _

private theorem disjoint_prefix_resize_parts {n m : ℕ} (k l k' l' : ℕ)
    (F : Row n → Row m → ℝ) (U : Row n) (V : Row m) :
    disjointPrefixResize k l k' l' F U V =
      disjointPrefixResize l k l' k' (fun Y X => F X Y) V U := by
  exact expect_comm (prefixResizeRows k k' U) (prefixResizeRows l l' V) _

private theorem disjoint_rank_resize_growth_law {n m : ℕ} (a b k l t d : ℕ) (hd : d ≤ l)
    (F G : Row n → Row m → ℝ) :
    disjointRankMean a b k l
      (fun U V X Y => F U V*disjointPrefixResize k l (k+t) d G X Y) =
    disjointRankMean a b k l (fun U V X Y =>
      F U V*(𝔼 A ∈ (slice n (k+t)).filter (X ⊆ ·), 𝔼 B ∈ Y.powersetCard d, G A B)) := by
  unfold disjointRankMean
  change (𝔼 U ∈ slice n a, 𝔼 V ∈ slice m b, 𝔼 X ∈ Uᶜ.powersetCard k,
    𝔼 Y ∈ Vᶜ.powersetCard l, F U V*disjointPrefixResize k l (k+t) d G X Y) = _
  refine expect_congr rfl fun U _ => expect_congr rfl fun V _ =>
    expect_congr rfl fun X _ => expect_congr rfl fun Y hY => ?_
  unfold disjointPrefixResize
  rw [prefix_resize_of_le Y (mem_powersetCard.mp hY).2 hd]
  simp only [prefixResizeRows,if_pos (Nat.le_add_right k t)]

/-- Under the short-window width ratios, privately resizing either
way costs at most the total number of changes divided by the smaller
original part width. -/
theorem disjoint_rank_private_resize_bound :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
    ∀ (n m a b k l k' l' : ℕ),
      0 < a → 0 < b →
      a ≤ 6*(k+1) → b ≤ 6*(l+1) →
      k' ≤ 6*a → l' ≤ 6*b →
      5*(a+max k k') ≤ 4*n → 5*(b+max l l') ≤ 4*m →
      K₀ ≤ a+(k+1) → K₀ ≤ b+(l+1) → k+l = k'+l' →
    ∀ (F G : Row n → Row m → ℝ),
      (∀ U V, |F U V| ≤ 1) → (∀ X Y, |G X Y| ≤ 1) →
    |disjointRankMean a b k l (fun U V X Y => F U V*disjointPrefixResize k l k' l' G X Y)-
      disjointRankMean a b k' l' (fun U V X Y => F U V*G X Y)| ≤
      ((max k k'-min k k' : ℕ) : ℝ)*C/min a b := by
  obtain ⟨K₀,C,hC,H⟩ := disjoint_rank_growth_product_bound
  refine ⟨K₀,C,hC,?_⟩
  intro n m a b k l k' l' ha hb hak hbl hk' hl' hn hm hK₀ hK₀' hTotal F G hF hG
  have hMin : (0 : ℝ) < ((min a b : ℕ) : ℝ) := by exact_mod_cast (show 0 < min a b by omega)
  by_cases h : k ≤ k'
  · let t := k'-k
    have ht : k+t = k' := by omega
    have hB := H n m a b k l t l' ha hak (by omega) (by omega) hK₀ (by omega) (by omega) F G hF hG
    dsimp only at hB
    rw [← disjoint_rank_resize_growth_law a b k l t l' (by omega),ht] at hB
    rw [max_eq_right h,min_eq_left h]
    refine hB.trans (div_le_div_of_nonneg_left (by positivity) hMin ?_)
    have hMin' : ((min a b : ℕ) : ℝ) ≤ a := by exact_mod_cast min_le_left a b
    have hNonneg : (0 : ℝ) ≤ (k+1 : ℕ) := by positivity
    linarith only [hMin',hNonneg]
  · have hl : l ≤ l' := by omega
    let t := l'-l
    have ht : l+t = l' := by omega
    have hB := H m n b a l k t k' hb hbl (by omega) (by omega) hK₀' (by omega) (by omega)
      (fun V U => F U V) (fun Y X => G X Y) (fun V U => hF U V) (fun Y X => hG X Y)
    dsimp only at hB
    rw [← disjoint_rank_resize_growth_law b a l k t k' (by omega),ht] at hB
    have hE := disjoint_rank_mean_parts a b k l
      (fun U V X Y => F U V*disjointPrefixResize k l k' l' G X Y)
    have hI := disjoint_rank_mean_parts a b k' l' (fun U V X Y => F U V*G X Y)
    rw [hE,hI]
    simp only [disjoint_prefix_resize_parts k l k' l' G]
    rw [max_eq_left (by omega : k' ≤ k),min_eq_right (by omega : k' ≤ k),show k-k' = t by omega]
    refine hB.trans (div_le_div_of_nonneg_left (by positivity) hMin ?_)
    have hMin' : ((min a b : ℕ) : ℝ) ≤ b := by exact_mod_cast min_le_right a b
    have hNonneg : (0 : ℝ) ≤ (l+1 : ℕ) := by positivity
    linarith only [hMin',hNonneg]

end WindowRanks
