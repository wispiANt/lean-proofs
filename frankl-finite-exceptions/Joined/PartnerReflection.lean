module

public import Mathlib.Data.Fin.Rev
public import Joined.PartnerMartingale

@[expose] public section

open Finset Window

namespace WindowRanks

/-- Reverse the common label order in each partner row. -/
def reversePartnerRows {M k q : ℕ} (X : PartnerRows M k q) : PartnerRows M k q :=
  fun i => ⟨(X i).val.map Fin.revPerm.toEmbedding,
    by simpa [Window.slice] using (X i).property⟩

theorem reversePartnerRows_involutive {M k q : ℕ} :
    Function.Involutive (@reversePartnerRows M k q) := by
  intro X
  funext i
  apply Subtype.ext
  ext z
  simp [reversePartnerRows, mem_map_equiv, Fin.revPerm]

private theorem reverse_prefix_row {M : ℕ} (X : Row M) (y : ℕ) (hy : y ≤ M) :
    prefixCount (M - y) (X.map Fin.revPerm.toEmbedding) = X.card - prefixCount y X := by
  have hEq : X.map Fin.revPerm.toEmbedding ∩ initialSegment M (M - y) =
      (X \ initialSegment M y).map Fin.revPerm.toEmbedding := by
    ext z
    simp only [mem_inter, mem_map_equiv, mem_sdiff, mem_initialSegment]
    change z.rev ∈ X ∧ z.val < M - y ↔ z.rev ∈ X ∧ ¬ z.rev.val < y
    have hz := z.isLt
    have he : z.val < M - y ↔ ¬ z.rev.val < y := by
      rw [Fin.val_rev]
      omega
    rw [he]
  unfold prefixCount
  rw [hEq, card_map, card_sdiff, inter_comm]

/-- Centered prefix counts change sign when the reflected experiment
is read at the complementary time. -/
theorem partner_count_reverse {M k q : ℕ} (X : PartnerRows M k q) {y : ℕ} (hy : y ≤ M)
    (hM : 0 < M) :
    partnerColumnCount (reversePartnerRows X) (M - y) -
        (((q : ℝ) * k) / M) * ((M - y : ℕ) : ℝ) =
      -(partnerColumnCount X y - (((q : ℝ) * k) / M) * y) := by
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hrow (i : Fin q) :
      ((partnerHistory (reversePartnerRows X) (M - y) i).card : ℝ) =
        k - ((partnerHistory X y i).card : ℝ) := by
    change (prefixCount (M - y) ((X i).val.map Fin.revPerm.toEmbedding) : ℝ) =
      k - (prefixCount y (X i).val : ℝ)
    have hsub : prefixCount y (X i).val ≤ (X i).val.card := card_le_card inter_subset_left
    rw [reverse_prefix_row _ _ hy, Nat.cast_sub hsub, mem_slice.mp (X i).property]
  have hsum :
      partnerColumnCount (reversePartnerRows X) (M - y) =
      (q : ℝ) * k - partnerColumnCount X y := by
    unfold partnerColumnCount
    simp_rw [hrow]
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, Nat.cast_sub hy]
  field_simp
  ring

/-- The two sides of the signed prefix event, reflected in the second
half. The factor four comes from two signs and the two halves. -/
theorem partner_bridge_crossing (M k q : ℕ) (hM : 0 < M)
    (hB : (q : ℝ) * k / M ≤ 2) (A slope : ℝ) (hA : 0 ≤ A)
    (hslope : 0 < slope) (hslope' : slope ≤ 1) :
    ((univ.filter (fun X : PartnerRows M k q => ∃ y ≤ M,
      A + slope * min y (M - y) ≤
        |partnerColumnCount X y - ((q : ℝ) * k / M) * y|)).card : ℝ) ≤
      4 * (Fintype.card (PartnerRows M k q) : ℝ) * Real.exp (-(slope * A / 32)) := by
  classical
  let c (X : PartnerRows M k q) (y : ℕ) :=
    partnerColumnCount X y - ((q : ℝ) * k / M) * y
  let I := (univ : Finset (PartnerRows M k q)).filter
    (fun X => ∃ y ≤ M / 2, A + slope * y ≤ (1 : ℝ) * c X y)
  let J := (univ : Finset (PartnerRows M k q)).filter
    (fun X => ∃ y ≤ M / 2, A + slope * y ≤ (-1 : ℝ) * c X y)
  let T := (univ : Finset (PartnerRows M k q)).filter (fun X => ∃ y ≤ M,
    A + slope * min y (M - y) ≤ |c X y|)
  have hI := partner_half_crossing M k q hM hB 1 (Or.inl rfl) A slope hA hslope hslope'
  have hJ := partner_half_crossing M k q hM hB (-1) (Or.inr rfl) A slope hA hslope hslope'
  have hsub : T ⊆ (I ∪ J) ∪ (I ∪ J).image reversePartnerRows := by
    intro X hX
    obtain ⟨_, y, hy, hcy⟩ := mem_filter.mp hX
    by_cases hhalf : y ≤ M / 2
    · have hmin : min y (M - y) = y := min_eq_left (by omega)
      rw [hmin] at hcy
      apply mem_union_left
      rcases le_abs.mp hcy with hp | hn
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, y, hhalf, by simpa using hp⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, y, hhalf, by simpa using hn⟩)
    · have hmin : min y (M - y) = M - y := min_eq_right (by omega)
      have hhalf' : M - y ≤ M / 2 := by omega
      have hre : c (reversePartnerRows X) (M - y) = -c X y := partner_count_reverse X hy hM
      rw [hmin, ← abs_neg (c X y), ← hre] at hcy
      apply mem_union_right
      refine mem_image.mpr ⟨reversePartnerRows X, ?_, reversePartnerRows_involutive X⟩
      rcases le_abs.mp hcy with hp | hn
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, M - y, hhalf', by simpa using hp⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, M - y, hhalf', by simpa using hn⟩)
  have hcard : T.card ≤ 2 * (I.card + J.card) := by
    have h := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_image_of_injective _ reversePartnerRows_involutive.injective] at h
    have h' := card_union_le I J
    omega
  have hcard' : (T.card : ℝ) ≤ 2 * ((I.card : ℝ) + J.card) := by exact_mod_cast hcard
  change (I.card : ℝ) ≤ _ at hI
  change (J.card : ℝ) ≤ _ at hJ
  exact hcard'.trans (by linarith only [hI, hJ])

end WindowRanks
