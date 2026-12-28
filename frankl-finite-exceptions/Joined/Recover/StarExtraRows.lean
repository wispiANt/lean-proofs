module

public import Joined.Recover.StarRankMass
public import Joined.Recover.StarSparseLink

@[expose] public section

open Finset LastStretch

namespace Window.Recover

private theorem star_rank_product_sum {I O : Finset ℕ} (hIO : Disjoint I O)
    (d : ℕ) (f : Finset ℕ → ℝ) :
    ∑ X ∈ (I ∪ O).powersetCard d, f X =
      ∑ j ∈ range (d+1), ∑ A ∈ I.powersetCard j, ∑ B ∈ O.powersetCard (d-j), f (A ∪ B) := by
  classical
  let pieces := fun j => (I.powersetCard j) ×ˢ (O.powersetCard (d-j))
  let S := (range (d+1)).sigma pieces
  have hsum : ∑ p ∈ S, f (p.2.1 ∪ p.2.2) =
      ∑ j ∈ range (d+1), ∑ A ∈ I.powersetCard j, ∑ B ∈ O.powersetCard (d-j), f (A ∪ B) := by
    unfold S pieces
    rw [Finset.sum_sigma]
    apply sum_congr rfl
    intro j _
    rw [sum_product]
  rw [← hsum]
  have hcutI {A B : Finset ℕ} (hA : A ⊆ I) (hB : B ⊆ O) : (A ∪ B) ∩ I = A := by
    have hb := disjoint_iff_inter_eq_empty.mp (hIO.symm.mono_left hB)
    rw [union_inter_distrib_right, inter_eq_left.mpr hA, hb, union_empty]
  have hcutO {A B : Finset ℕ} (hA : A ⊆ I) (hB : B ⊆ O) : (A ∪ B) ∩ O = B := by
    have ha := disjoint_iff_inter_eq_empty.mp (hIO.mono_left hA)
    rw [union_inter_distrib_right, inter_eq_left.mpr hB, ha, empty_union]
  symm
  apply sum_bij (fun p _ => p.2.1 ∪ p.2.2)
  · rintro ⟨j,A,B⟩ hp
    obtain ⟨hj,hp⟩ := mem_sigma.mp hp
    obtain ⟨hA,hB⟩ := mem_product.mp hp
    obtain ⟨ha, hac⟩ := mem_powersetCard.mp hA
    obtain ⟨hb, hbc⟩ := mem_powersetCard.mp hB
    have hj' := mem_range.mp hj
    exact mem_powersetCard.mpr ⟨union_subset_union ha hb, by
      rw [card_union_of_disjoint (hIO.mono ha hb), hac, hbc]; omega⟩
  · rintro ⟨j,A,B⟩ hp ⟨k,C,D⟩ hq h
    obtain ⟨hA,hB⟩ := mem_product.mp (mem_sigma.mp hp).2
    obtain ⟨hC,hD⟩ := mem_product.mp (mem_sigma.mp hq).2
    change A ∪ B = C ∪ D at h
    change A ∈ I.powersetCard j at hA
    change B ∈ O.powersetCard (d-j) at hB
    change C ∈ I.powersetCard k at hC
    change D ∈ O.powersetCard (d-k) at hD
    have hAC : A = C := by
      rw [← hcutI (mem_powersetCard.mp hA).1 (mem_powersetCard.mp hB).1, h,
        hcutI (mem_powersetCard.mp hC).1 (mem_powersetCard.mp hD).1]
    have hBD : B = D := by
      rw [← hcutO (mem_powersetCard.mp hA).1 (mem_powersetCard.mp hB).1, h,
        hcutO (mem_powersetCard.mp hC).1 (mem_powersetCard.mp hD).1]
    have hjk : j = k := (mem_powersetCard.mp hA).2.symm.trans
      (hAC ▸ (mem_powersetCard.mp hC).2)
    subst C; subst D; subst k
    rfl
  · intro X hX
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hX
    have hXO : X \ I ⊆ O := fun x hx => (mem_union.mp (hsub (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2
    have hsplit := card_sdiff_add_card_inter X I
    refine ⟨⟨(X ∩ I).card, X ∩ I, X \ I⟩, mem_sigma.mpr
      ⟨mem_range.mpr (by change (X ∩ I).card < d+1; omega), mem_product.mpr
        ⟨mem_powersetCard.mpr ⟨inter_subset_right,rfl⟩, mem_powersetCard.mpr ⟨hXO,by change (X \ I).card = d-(X ∩ I).card; omega⟩⟩⟩, ?_⟩
    rw [union_comm, sdiff_union_inter]
  · intros
    rfl

/-- The combinatorial extra-row estimate behind (8.1), including the zero
rank and the factorial decay of the number of rows at positive ranks. -/
theorem star_extra_row_count {I O : Finset ℕ} {d : ℕ} (hd : 0 < d)
    (_hI : I.Nonempty) (hO : d < O.card) (hIO : Disjoint I O)
    (G : Finset ℕ → Prop)
    (hshift : ∀ A ⊆ I, ∀ B ⊆ O, ∀ x ∈ A, ∀ y ∈ O \ B,
      G (A ∪ B) → G (A.erase x ∪ insert y B)) :
    let β := avg I 1 (fun A => avg O (d-1) (fun B => passRow G (A ∪ B)))
    ∑ X ∈ (I ∪ O).powersetCard d, passRow G X ≤
      (O.card.choose d : ℝ) * avg O d (passRow G) +
      β * (O.card.choose d : ℝ) * Real.exp ((I.card : ℝ)*d/(O.card-d)) := by
  classical
  let F := fun A B => passRow G (A ∪ B)
  let β := avg I 1 (fun A => avg O (d-1) (F A))
  have hβ : 0 ≤ β := avg_nonneg fun A _ _ => avg_nonneg fun B _ _ => by
    by_cases h : G (A ∪ B) <;> simp [F, passRow, h]
  have hshift' : ∀ A ⊆ I, ∀ B ⊆ O, ∀ x ∈ A, ∀ y ∈ O \ B,
      F A B ≤ F (A.erase x) (insert y B) := by
    intro A hA B hB x hx y hy
    change passRow G (A ∪ B) ≤ passRow G (A.erase x ∪ insert y B)
    by_cases h : G (A ∪ B)
    · have hh := hshift A hA B hB x hx y hy h
      unfold passRow
      rw [ite_eq_left h, ite_eq_left hh]
    · unfold passRow
      rw [ite_eq_right h]
      split_ifs <;> norm_num
  have hfactor (j : ℕ) :
      (∑ A ∈ I.powersetCard j, ∑ B ∈ O.powersetCard (d-j), F A B) =
        (I.card.choose j : ℝ) * O.card.choose (d-j) *
          avg I j (fun A => avg O (d-j) (F A)) := by
    unfold avg
    simp_rw [← sum_div, div_div, mul_comm (↑(O.card.choose (d-j)) : ℝ)]
    by_cases h : (I.card.choose j : ℝ) * O.card.choose (d-j) = 0
    · rw [h, zero_mul]
      rcases mul_eq_zero.mp h with hI' | hO'
      · have hI'' : (I.powersetCard j).card = 0 := by rw [card_powersetCard]; exact_mod_cast hI'
        simp [card_eq_zero.mp hI'']
      · have hO'' : (O.powersetCard (d-j)).card = 0 := by rw [card_powersetCard]; exact_mod_cast hO'
        simp [card_eq_zero.mp hO'']
    · exact (mul_div_cancel₀ _ h).symm
  change _ ≤ _ + β * _ * _
  rw [star_rank_product_sum hIO]
  change (∑ j ∈ range (d+1), ∑ A ∈ I.powersetCard j, ∑ B ∈ O.powersetCard (d-j), F A B) ≤ _
  rw [← add_sum_erase _ _ (mem_range.mpr (by omega : 0 < d+1)), hfactor 0]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, avg_zero, empty_union, F]
  apply add_le_add_right
  have hsum : (range (d+1)).erase 0 = (range (d+1)).filter (fun j => 0 < j) := by
    ext j
    simp [Nat.pos_iff_ne_zero, and_comm]
  rw [hsum]
  calc
    _ ≤ ∑ j ∈ (range (d+1)).filter (fun j => 0 < j),
        β * ((I.card.choose j : ℝ) * O.card.choose (d-j)) := by
      apply sum_le_sum
      intro j hj
      rw [hfactor, mul_comm β]
      obtain ⟨hj₁,hpos⟩ := mem_filter.mp hj
      have hjd : j ≤ d := by have := mem_range.mp hj₁; omega
      by_cases hji : j ≤ I.card
      · exact mul_le_mul_of_nonneg_left
          (star_rank_density_le_one hO.le hpos hjd hji F hshift') (by positivity)
      · simp [Nat.choose_eq_zero_of_lt (not_le.mp hji)]
    _ ≤ _ := by
      rw [← mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (star_rank_atom_sum I.card hO) hβ

end Window.Recover
