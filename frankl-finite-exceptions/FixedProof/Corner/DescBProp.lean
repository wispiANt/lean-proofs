module

public import FixedProof.Corner.MainGb
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

/-! The proportions of a family closed under deletion decrease with the rank. -/
open Finset
namespace Corner
open LargeT

theorem dom_sub {m : ℕ} {T : Finset (Finset ℕ)} (hd : DomC m T) (hT : T ⊆ (range m).powerset) {I J : Finset ℕ} (hI : I ∈ T) (hJ : J ⊆ I) :
    J ∈ T := hd I hI J (hJ.trans (mem_powerset.1 (hT hI))) fun _ _ => card_le_card (inter_subset_inter_right hJ)

theorem prop_anti {m : ℕ} {T : Finset (Finset ℕ)} (hd : DomC m T) (hT : T ⊆ (range m).powerset) (j : ℕ) :
    prop m T (j + 1) ≤ prop m T j := by
  by_cases hj : j + 1 ≤ m
  swap
  · have : prop m T (j + 1) = 0 := by unfold prop; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [this]; exact prop_nonneg _ _ _
  have cnt : (T.filter fun I => I.card = j + 1).card * (j + 1) ≤ (T.filter fun I => I.card = j).card * (m - j) := by
    refine card_mul_le_card_mul (fun I J => J ⊆ I) (fun I hI => ?_) (fun J hJ => ?_)
    · obtain ⟨h1, h2⟩ := mem_filter.1 hI
      have : (I.powersetCard j).card = j + 1 := by rw [card_powersetCard, h2]; simp
      rw [← this]
      refine card_le_card fun J hJ => ?_
      obtain ⟨h3, h4⟩ := mem_powersetCard.1 hJ
      exact mem_filter.2 ⟨mem_filter.2 ⟨dom_sub hd hT h1 h3, h4⟩, h3⟩
    · obtain ⟨h1, h2⟩ := mem_filter.1 hJ
      have hJm := mem_powerset.1 (hT h1)
      have : (range m \ J).card = m - j := by rw [card_sdiff_of_subset hJm, card_range, h2]
      rw [← this]
      refine le_trans (card_le_card (t := (range m \ J).image fun x => insert x J) fun I hI => ?_) card_image_le
      obtain ⟨h3, h4⟩ := mem_filter.1 hI
      obtain ⟨h5, h6⟩ := mem_filter.1 h3
      have : (I \ J).card = 1 := by rw [card_sdiff_of_subset h4, h6, h2]; omega
      obtain ⟨x, hx⟩ := card_eq_one.1 this
      have hxI : x ∈ I \ J := by rw [hx]; exact mem_singleton_self x
      refine mem_image.2 ⟨x, mem_sdiff.2 ⟨mem_powerset.1 (hT h5) (mem_sdiff.1 hxI).1, (mem_sdiff.1 hxI).2⟩, ?_⟩
      rw [insert_eq, ← hx, sdiff_union_of_subset h4]
  unfold prop
  have c1 : (0:ℝ) < m.choose (j + 1) := by exact_mod_cast Nat.choose_pos hj
  have c2 : (0:ℝ) < m.choose j := by exact_mod_cast Nat.choose_pos (by omega : j ≤ m)
  have c3 : (m.choose (j + 1) : ℝ) * (j + 1) = m.choose j * ((m - j : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq m j
  have h1 : (((T.filter fun I => I.card = j + 1).card : ℕ) : ℝ) * (j + 1) ≤ ((T.filter fun I => I.card = j).card : ℕ) * ((m - j : ℕ) : ℝ) := by
    exact_mod_cast cnt
  have hmj : (0:ℝ) < ((m - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - j)
  rw [div_le_div_iff₀ c1 c2]
  refine le_of_mul_le_mul_right ?_ hmj
  calc _ = (((T.filter fun I => I.card = j + 1).card : ℕ) : ℝ) * (m.choose j * ((m - j : ℕ) : ℝ)) := by ring
    _ = ((((T.filter fun I => I.card = j + 1).card : ℕ) : ℝ) * (j + 1)) * m.choose (j + 1) := by rw [← c3]; ring
    _ ≤ (((T.filter fun I => I.card = j).card : ℕ) * ((m - j : ℕ) : ℝ)) * m.choose (j + 1) := by gcongr
    _ = _ := by ring

end Corner
