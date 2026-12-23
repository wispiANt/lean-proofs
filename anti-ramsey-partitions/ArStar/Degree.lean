module

public import ArStar.Shadow

@[expose] public section

/-! An intersecting family of `k`-sets on `2k+1` points, seen from one point. -/

namespace ArStar

open Finset

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Sets `E` of size `k-1` avoiding `v` for which `v ∪ E` is not in the family. -/
def badAt (k : ℕ) (F : Finset (Finset W)) (v : W) : Finset (Finset W) :=
  (powersetCard (k - 1) (univ.erase v)).filter fun E => insert v E ∉ F

/-- Members that avoid `v`. -/
def away (F : Finset (Finset W)) (v : W) : Finset (Finset W) := F.filter fun S => v ∉ S

variable {k : ℕ} {F : Finset (Finset W)}

lemma card_star (hk : 1 ≤ k) (hW : Fintype.card W = 2 * k + 1) (hF : ∀ S ∈ F, S.card = k) (v : W) :
    (F.filter fun S => v ∈ S).card + (badAt k F v).card = (2 * k).choose (k - 1) := by
  have h1 : (F.filter fun S => v ∈ S).card =
      ((powersetCard (k - 1) (univ.erase v)).filter fun E => insert v E ∈ F).card := by
    refine card_bij (fun S _ => S.erase v) ?_ ?_ ?_
    · intro S hS
      obtain ⟨h1, h2⟩ := mem_filter.1 hS
      refine mem_filter.2 ⟨mem_powersetCard.2 ⟨erase_subset_erase _ (subset_univ _), ?_⟩, ?_⟩
      · rw [card_erase_of_mem h2, hF S h1]
      · rwa [insert_erase h2]
    · intro S hS T hT h
      rw [← insert_erase (mem_filter.1 hS).2, ← insert_erase (mem_filter.1 hT).2, h]
    · intro E hE
      obtain ⟨h1, h2⟩ := mem_filter.1 hE
      have h3 : v ∉ E := fun h => by have := (mem_powersetCard.1 h1).1 h; simp at this
      exact ⟨insert v E, mem_filter.2 ⟨h2, mem_insert_self _ _⟩, erase_insert h3⟩
  rw [h1, badAt, card_filter_add_card_filter_not, card_powersetCard, card_erase_of_mem (mem_univ _),
    card_univ, hW]
  rfl

lemma card_split (v : W) : (F.filter fun S => v ∈ S).card + (away F v).card = F.card :=
  card_filter_add_card_filter_not _

/-- Some point lies in at least the average number of members. -/
lemma exists_degree (hW : Fintype.card W = 2 * k + 1) (hF : ∀ S ∈ F, S.card = k) :
    ∃ v : W, k * F.card ≤ (2 * k + 1) * (F.filter fun S => v ∈ S).card := by
  have h1 : ∑ v : W, (F.filter fun S => v ∈ S).card = k * F.card := by
    simp only [card_filter]
    rw [sum_comm]
    have : ∀ S ∈ F, ∑ v : W, (if v ∈ S then 1 else 0) = k := by
      intro S hS
      rw [← card_filter, filter_mem_eq_inter, univ_inter, hF S hS]
    rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_comm]
  have hne : (univ : Finset W).Nonempty := by rw [← card_pos, card_univ, hW]; omega
  by_contra hcon
  push Not at hcon
  have h2 := sum_lt_sum_of_nonempty hne fun v _ => hcon v
  rw [← mul_sum, h1, sum_const, card_univ, hW, smul_eq_mul] at h2
  exact lt_irrefl _ h2

/-- The complements of the members that avoid `v`. -/
lemma under_bad (hW : Fintype.card W = 2 * k + 1) (hF : ∀ S ∈ F, S.card = k)
    (hint : ∀ S ∈ F, ∀ T ∈ F, ¬ Disjoint S T) (v : W) :
    ∃ 𝒜 : Finset (Finset W), 𝒜.card = (away F v).card ∧ (∀ A ∈ 𝒜, A.card = k) ∧
      Under 𝒜 (badAt k F v) := by
  have hv : ∀ S ∈ away F v, S ∈ F ∧ v ∉ S := fun S hS => mem_filter.1 hS
  refine ⟨(away F v).image fun S => (insert v S)ᶜ, ?_, ?_, ?_⟩
  · refine card_image_of_injOn fun S hS T hT h => ?_
    have : insert v S = insert v T := compl_injective h
    rw [← erase_insert (hv S hS).2, this, erase_insert (hv T hT).2]
  · intro A hA
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hA
    rw [card_compl, card_insert_of_notMem (hv S hS).2, hF S (hv S hS).1, hW]; omega
  · intro A hA x hx
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hA
    obtain ⟨h1, h2⟩ := hv S hS
    have hc : ((insert v S)ᶜ).card = k := by
      rw [card_compl, card_insert_of_notMem h2, hF S h1, hW]; omega
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩
    · intro y hy
      rw [mem_erase, mem_compl, mem_insert] at hy
      rw [mem_erase]; exact ⟨fun h => hy.2 (Or.inl h), mem_univ _⟩
    · rw [card_erase_of_mem hx, hc]
    · intro h
      refine hint S h1 _ h ?_
      rw [Finset.disjoint_left]
      intro y hy hy'
      rw [mem_insert, mem_erase, mem_compl, mem_insert] at hy'
      rcases hy' with rfl | hy'
      · exact h2 hy
      · exact hy'.2 (Or.inr hy)

/-- Few bad sets at `v`: the members avoiding `v` are fewer by a factor `(k-1)/k`. -/
lemma away_small (hk : 2 ≤ k) (hW : Fintype.card W = 2 * k + 1) (hF : ∀ S ∈ F, S.card = k)
    (hint : ∀ S ∈ F, ∀ T ∈ F, ¬ Disjoint S T) (v : W)
    (h : (badAt k F v).card < (2 * k - 2).choose (k - 1)) :
    k * (away F v).card ≤ (k - 1) * (badAt k F v).card := by
  obtain ⟨𝒜, h1, h2, h3⟩ := under_bad hW hF hint v
  have h4 : 𝒜.card ≤ (2 * k - 2).choose k := by
    by_contra hcon
    have := kk_lovasz (α := W) (by omega : 1 ≤ k) (by omega : k ≤ 2 * k - 2) (by omega) h2 h3
      (by omega)
    omega
  have := kk_linear (α := W) (r := k) (t := 2 * k - 2) (by omega) h2 h3 h4
  rwa [h1, show 2 * k - 2 - k + 1 = k - 1 by omega] at this

/-- Fewer bad sets than `C(2k-1,k-1)`: a bound through the missing sets. -/
lemma away_missing (hk : 2 ≤ k) (hW : Fintype.card W = 2 * k + 1) (hF : ∀ S ∈ F, S.card = k)
    (hint : ∀ S ∈ F, ∀ T ∈ F, ¬ Disjoint S T) (v : W) {δ : ℕ} (hδ0 : 0 < δ)
    (h : δ + (badAt k F v).card ≤ (2 * k - 1).choose (k - 1)) :
    ∃ 𝒳 ℰ : Finset (Finset (Fin (2 * k + 1))), (∀ S ∈ 𝒳, S.card = k) ∧ Under 𝒳 ℰ ∧
      𝒳.card = δ ∧ ℰ.card + (away F v).card = (2 * k - 1).choose k := by
  obtain ⟨𝒜, h1, h2, h3⟩ := under_bad hW hF hint v
  have h4 : 𝒜.card ≤ (2 * k - 1).choose k := by
    by_contra hcon
    have := kk_lovasz (α := W) (by omega : 1 ≤ k) (by omega : k ≤ 2 * k - 1) (by omega) h2 h3
      (by omega)
    omega
  have := kk_missing (by omega) (by omega) h2 h3 h4 h
  rwa [h1, hW] at this

lemma choose_half (hk : 1 ≤ k) : (2 * k - 1).choose k = (2 * k - 1).choose (k - 1) := by
  rw [← Nat.choose_symm (by omega : k - 1 ≤ 2 * k - 1)]; congr 1; omega

/-- With `t`: `k δ ≤ (t-k+1) (δ + b)` where `b` is the deficiency of the family. -/
lemma missing_linear (hk : 2 ≤ k) (hW : Fintype.card W = 2 * k + 1) (hF : ∀ S ∈ F, S.card = k)
    (hint : ∀ S ∈ F, ∀ T ∈ F, ¬ Disjoint S T) (v : W) {δ b t : ℕ} (hδ0 : 0 < δ)
    (hb : F.card + b = (2 * k).choose (k - 1))
    (h : δ + (badAt k F v).card = (2 * k - 1).choose (k - 1)) (ht : t ≤ 2 * k - 1)
    (hδ : δ ≤ t.choose k) : k * δ ≤ (t - k + 1) * (δ + b) := by
  obtain ⟨𝒳, ℰ, h1, h2, h3, h4⟩ := away_missing hk hW hF hint v hδ0 h.le
  have h5 := kk_linear (α := Fin (2 * k + 1)) (r := k) (t := t) (by rw [Fintype.card_fin]; omega) h1 h2
    (by rw [h3]; exact hδ)
  have h6 := card_star (by omega) hW hF v
  have h7 := card_split (F := F) v
  rw [choose_half (by omega)] at h4
  have : ℰ.card = δ + b := by omega
  rwa [h3, this] at h5

/-- The two step version. -/
lemma missing_two (hk : 2 ≤ k) (hW : Fintype.card W = 2 * k + 1) (hF : ∀ S ∈ F, S.card = k)
    (hint : ∀ S ∈ F, ∀ T ∈ F, ¬ Disjoint S T) (v : W) {x b t t' : ℕ} (hkt : k ≤ t)
    (hb : F.card + b = (2 * k).choose (k - 1)) (ht : t ≤ 2 * k - 1) (htt : t' ≤ t)
    (h : t.choose k + x + (badAt k F v).card = (2 * k - 1).choose (k - 1))
    (hx : x ≤ t'.choose (k - 1)) :
    (t' - (k - 1) + 1) * t.choose (k - 1) + (k - 1) * x ≤
      (t' - (k - 1) + 1) * (t.choose k + x + b) := by
  have hpos := Nat.choose_pos hkt
  obtain ⟨𝒳, ℰ, h1, h2, h3, h4⟩ := away_missing hk hW hF hint v (by omega) h.le
  have h5 := kk_two (α := Fin (2 * k + 1)) hk hkt (by rw [Fintype.card_fin]; omega) htt h1 h2 h3 hx
  have h6 := card_star (by omega) hW hF v
  have h7 := card_split (F := F) v
  rw [choose_half (by omega)] at h4
  have : ℰ.card = t.choose k + x + b := by omega
  rwa [this] at h5

end ArStar
