module

public import Joined.PaddedCompletion
public import Joined.RemovalCoupling

@[expose] public section

open Finset

namespace WindowRanks

open Classical in
/-- The passing indicator after padding the outside part. -/
noncomputable def paddedOutsideTest (D : Finset (Finset ℕ × Finset ℕ)) (U X Y : Finset ℕ) : ℝ :=
  if paddingAccepts D U X Y then 1 else 0

/-- A real row of the full outside size has no deficit to complete. -/
theorem padding_passes_iff_real {D : Finset (Finset ℕ × Finset ℕ)} {U X Y : Finset ℕ}
    {k : ℕ} (hk : ∀ W Z, (W, Z) ∈ D → Z.card = k)
    (hY : Y ⊆ U) (hcard : Y.card = k) :
    paddingAccepts D U X Y ↔ (X, Y) ∈ D := by
  constructor
  · rintro ⟨Z, hD, hZU, hsub⟩
    have hsub' : Y ⊆ Z := (inter_eq_left.mpr hY) ▸ hsub
    have he : Y = Z := eq_of_subset_of_card_le hsub' (by rw [hcard, hk X Z hD])
    exact he.symm ▸ hD
  · intro hD
    exact ⟨Y, hD, hY, inter_subset_left⟩

private theorem padded_test_reverse_shift (D : Finset (Finset ℕ × Finset ℕ))
    (U P X : Finset ℕ) (hP : ∀ x ∈ U, ∀ y ∈ P, x < y)
    (hs : ∀ X Y, (X, Y) ∈ D → ∀ x ∈ Y, ∀ y ∈ U, y ∉ Y → x < y →
      (X, insert y (Y.erase x)) ∈ D) :
    ∀ (Y : Finset (OrderDual ℕ)), Y ⊆ U ∪ P →
      ∀ a ∈ Y, ∀ b ∈ U ∪ P, b ∉ Y → a < b →
        -paddedOutsideTest D U X Y ≤ -paddedOutsideTest D U X (insert b (Y.erase a)) := by
  classical
  intro Yd HY ad ha b hb hbn hab
  let Y : Finset ℕ := Yd
  let a : ℕ := ad
  change Y ⊆ U ∪ P at HY
  change a ∈ Y at ha
  change b ∉ Y at hbn
  change b < a at hab
  change -paddedOutsideTest D U X Y ≤ -paddedOutsideTest D U X (insert b (Y.erase a))
  by_cases H : paddingAccepts D U X (insert b (Y.erase a))
  · have hstart : (insert b (Y.erase a) : Finset ℕ) ⊆ U ∪ P :=
      insert_subset hb ((erase_subset _ _).trans HY)
    have hb' : b ∈ (insert b (Y.erase a) : Finset ℕ) := mem_insert_self _ _
    have ha' : a ∉ (insert b (Y.erase a) : Finset ℕ) := by
      simp [ne_of_gt hab]
    have hBack : (insert a ((insert b (Y.erase a)).erase b) : Finset ℕ) = Y := by
      rw [erase_insert (fun h => hbn ((mem_erase.mp h).2)), insert_erase ha]
    have hY := padding_outside_shift D U P hP hs hstart H hb' ha' hab
    rw [hBack] at hY
    simp [paddedOutsideTest, H, hY]
  · have hTest : paddedOutsideTest D U X (insert b (Y.erase a)) = 0 := by
      simp [paddedOutsideTest, H]
    rw [hTest, neg_zero]
    unfold paddedOutsideTest
    split <;> norm_num

/-- Adding large dummy labels does not decrease density on the
outside slice, with the passing test defined by real completion. -/
theorem padding_average_lower (D : Finset (Finset ℕ × Finset ℕ))
    (U P X : Finset ℕ) (hP : ∀ x ∈ U, ∀ y ∈ P, x < y)
    (hs : ∀ X Y, (X, Y) ∈ D → ∀ x ∈ Y, ∀ y ∈ U, y ∉ Y → x < y →
      (X, insert y (Y.erase x)) ∈ D)
    (k : ℕ) (hk : k ≤ U.card) (hsize : ∀ X Y, (X, Y) ∈ D → Y.card = k) :
    sliceAvg U k (fun Y => if (X, Y) ∈ D then 1 else 0) ≤
      sliceAvg (U ∪ P) k (paddedOutsideTest D U X) := by
  classical
  have hsep : ∀ a ∈ ((U ∪ P) \ U : Finset (OrderDual ℕ)),
      ∀ b ∈ (U : Finset (OrderDual ℕ)), a < b := by
    intro a ha b hb
    obtain ⟨ha₁, ha₂⟩ := mem_sdiff.mp ha
    exact hP b hb a ((mem_union.mp ha₁).resolve_left ha₂)
  have HH := remove_initial_segment_increases_average
    (U ∪ P : Finset (OrderDual ℕ)) U subset_union_left hsep k hk
    (fun Y => -paddedOutsideTest D U X Y) (padded_test_reverse_shift D U P X hP hs)
  have hneg {V : Finset ℕ} : sliceAvg V k (fun Y => -paddedOutsideTest D U X Y) =
      -sliceAvg V k (paddedOutsideTest D U X) := by
    unfold sliceAvg
    rw [sum_neg_distrib, neg_div]
  change sliceAvg (U ∪ P) k (fun Y => -paddedOutsideTest D U X Y) ≤
    sliceAvg U k (fun Y => -paddedOutsideTest D U X Y) at HH
  rw [hneg, hneg, neg_le_neg_iff] at HH
  refine Eq.trans_le ?_ HH
  apply avg_congr
  intro Y hY hcard
  unfold paddedOutsideTest
  simp only [padding_passes_iff_real hsize hY hcard]

/-- Conditional link densities of retained real labels also improve
under padding, since the fixed label is not used in the replacement. -/
theorem padding_link_lower (D : Finset (Finset ℕ × Finset ℕ))
    (U P X : Finset ℕ) (hP : ∀ x ∈ U, ∀ y ∈ P, x < y)
    (hs : ∀ X Y, (X, Y) ∈ D → ∀ x ∈ Y, ∀ y ∈ U, y ∉ Y → x < y →
      (X, insert y (Y.erase x)) ∈ D)
    (k : ℕ) (hk : k + 1 ≤ U.card) (hsize : ∀ X Y, (X, Y) ∈ D → Y.card = k + 1)
    {z : ℕ} (hz : z ∈ U) :
    sliceAvg (U.erase z) k (fun Y => if (X, insert z Y) ∈ D then 1 else 0) ≤
      sliceAvg ((U ∪ P).erase z) k (fun Y => paddedOutsideTest D U X (insert z Y)) := by
  classical
  have hsep : ∀ a ∈ ((U ∪ P) \ U : Finset (OrderDual ℕ)),
      ∀ b ∈ (U : Finset (OrderDual ℕ)), a < b := by
    intro a ha b hb
    obtain ⟨ha₁, ha₂⟩ := mem_sdiff.mp ha
    exact hP b hb a ((mem_union.mp ha₁).resolve_left ha₂)
  have HH := remove_initial_segment_increases_link
    (U ∪ P : Finset (OrderDual ℕ)) U subset_union_left hsep k hk
    (fun Y => -paddedOutsideTest D U X Y) (padded_test_reverse_shift D U P X hP hs) z hz
  change sliceAvg ((U ∪ P).erase z) k (fun Y => -paddedOutsideTest D U X (insert z Y)) ≤
    sliceAvg (U.erase z) k (fun Y => -paddedOutsideTest D U X (insert z Y)) at HH
  have hneg {V : Finset ℕ} : sliceAvg V k (fun Y => -paddedOutsideTest D U X (insert z Y)) =
      -sliceAvg V k (fun Y => paddedOutsideTest D U X (insert z Y)) := by
    unfold sliceAvg
    rw [sum_neg_distrib, neg_div]
  rw [hneg, hneg, neg_le_neg_iff] at HH
  refine Eq.trans_le ?_ HH
  apply avg_congr
  intro Y hY hcard
  have hzY : z ∉ Y := fun H => (mem_erase.mp (hY H)).1 rfl
  have hYU : insert z Y ⊆ U := insert_subset hz (hY.trans (erase_subset _ _))
  have hYcard : (insert z Y).card = k + 1 := by rw [card_insert_of_notMem hzY, hcard]
  unfold paddedOutsideTest
  simp only [padding_passes_iff_real hsize hYU hYcard]

end WindowRanks
