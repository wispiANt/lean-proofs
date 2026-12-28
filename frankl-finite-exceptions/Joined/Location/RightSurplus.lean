module

public import Joined.Location.JoinCompression
public import Joined.Location.RightEndTest

@[expose] public section

namespace Window.Location

open Finset

/-- On a surplus rank, delete every zero in the enlarged suffix and
delete the remaining zeros uniformly in the preceding part. The
last-zero fallback dominates this comparison. Its uniform mean is
the shorter slice with the suffix filled. -/
theorem right_surplus_prefix_mean {b b' N k l : ℕ} (hb : b' ≤ b) (hl : l ≤ N)
    (hk : k ≤ b') (Y : Row N) (hY : Y.card = l)
    (f : Test (b'+l)) (hf : ShiftedTest (d := k+l) f) :
    expectation (slice b' k) (fun X => f (joinParts X (univ : Row l))) ≤
      expectation (slice b k) (fun X =>
        rightmostDeletion (Nat.add_le_add_right hk l) (Nat.add_le_add hb hl) f (joinParts X Y)) := by
  let g (X : Row b') := f (joinParts X (univ : Row l))
  rw [← deletion_test_mean hk hb g]
  unfold expectation
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro X hX
  let T := (slice b b').filter (fun I => X ⊆ I)
  have hT : T.card = (b-k).choose (b'-k) := by
    unfold T slice
    rw [card_filter_powersetCard_subset _ _ _ (subset_univ X)
      (mem_slice.mp hX ▸ hk),card_univ,Fintype.card_fin,mem_slice.mp hX]
  have hp : (0:ℝ) < (b-k).choose (b'-k) := by exact_mod_cast Nat.choose_pos (by omega : b'-k ≤ b-k)
  change (∑ I ∈ T, (if hI : I.card = b' then g (compression I hI X) else 0)) / _ ≤ _
  apply (div_le_iff₀ hp).2
  rw [← hT,mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro I hI
  have hIb := mem_slice.mp (mem_filter.mp hI).1
  have hXI := (mem_filter.mp hI).2
  have hjoin : (joinParts X Y).card = k+l := by rw [join_parts_card,mem_slice.mp hX,hY]
  have hret : (joinParts I Y).card = b'+l := by rw [join_parts_card,hIb,hY]
  have hsub : joinParts X Y ⊆ joinParts I Y := by
    unfold joinParts
    exact union_subset_union (map_subset_map.mpr hXI) (subset_refl _)
  have h := rightmost_zero_deletion_dominates (Nat.add_le_add_right hk l)
    (Nat.add_le_add hb hl) (joinParts X Y) hjoin (joinParts I Y) hret hsub f hf
  rw [dite_eq_left hIb]
  have hAll : compression Y hY Y = (univ : Row l) := by
    apply eq_univ_of_forall
    intro x
    exact mem_filter.mpr ⟨mem_univ _,orderEmbOfFin_mem _ _ _⟩
  rw [compression_join_parts I X Y Y hIb hY,hAll] at h
  rw [rightmostDeletion,dite_eq_left hjoin]
  exact h

end Window.Location
