module

public import Joined.Location.RankTestMean

@[expose] public section

namespace Window.Location

open Finset

def naturalRank (L d b j : ℕ) : Finset (Row L) :=
  (slice L d).filter fun X => prefixCount b X = j

noncomputable def naturalRankWeight (L d b j : ℕ) : ℝ :=
  ((naturalRank L d b j).card:ℝ)/(L.choose d:ℝ)

theorem natural_rank_uniform_mean {L d b : ℕ} (g : Test L) :
    ∑ j ∈ range (d+1), naturalRankWeight L d b j * expectation (naturalRank L d b j) g =
      expectation (slice L d) g := by
  have hC : (slice L d).card = L.choose d := by rw [slice,card_powersetCard,card_univ,Fintype.card_fin]
  have he (j : ℕ) :
      naturalRankWeight L d b j * expectation (naturalRank L d b j) g =
        (∑ X ∈ naturalRank L d b j, g X) / (L.choose d:ℝ) := by
    by_cases h : (naturalRank L d b j).card = 0
    · simp [naturalRankWeight,expectation,card_eq_zero.mp h]
    · have hC : ((naturalRank L d b j).card:ℝ) ≠ 0 := by exact_mod_cast h
      unfold naturalRankWeight expectation
      field_simp
  have hR : ∀ X ∈ slice L d, prefixCount b X ∈ range (d+1) := by
    intro X hX
    have hh : prefixCount b X ≤ X.card := card_le_card inter_subset_left
    exact mem_range.mpr (Nat.lt_succ_of_le (hh.trans_eq (mem_slice.mp hX)))
  simp_rw [he,← sum_div,expectation,hC]
  congr 1
  exact sum_fiberwise_of_maps_to hR g

theorem natural_rank_weight_one {L d b : ℕ} (hd : d ≤ L) :
    ∑ j ∈ range (d+1), naturalRankWeight L d b j = 1 := by
  have h := natural_rank_uniform_mean (L := L) (d := d) (b := b) (fun _ => 1)
  have he (j : ℕ) : naturalRankWeight L d b j*expectation (naturalRank L d b j) (fun _ => 1) =
      naturalRankWeight L d b j := by
    by_cases h : (naturalRank L d b j).card = 0
    · simp [naturalRankWeight,h]
    · unfold expectation
      rw [sum_const,nsmul_eq_mul,mul_one,div_self (by exact_mod_cast h : ((naturalRank L d b j).card:ℝ) ≠ 0),
        mul_one]
  simp_rw [he] at h
  rw [h]
  unfold expectation
  rw [sum_const,nsmul_eq_mul,mul_one,div_self]
  rw [slice,card_powersetCard,card_univ,Fintype.card_fin]
  exact_mod_cast (Nat.choose_pos hd).ne'

theorem natural_rank_impossible {L d b j : ℕ} (hb : b ≤ L) (h : L-b < d-j) :
    naturalRank L d b j = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro X hx
  obtain ⟨hX,hj⟩ := mem_filter.mp hx
  have hh := card_sdiff_add_card_inter X (initialSegment L b)
  change (X ∩ initialSegment L b).card = j at hj
  rw [hj,mem_slice.mp hX] at hh
  have he : X \ initialSegment L b ⊆ (initialSegment L b)ᶜ := fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2
  have hi := card_le_card he
  rw [card_compl,Fintype.card_fin,card_initialSegment hb] at hi
  omega

end Window.Location
