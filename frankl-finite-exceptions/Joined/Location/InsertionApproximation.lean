module

public import Joined.Location.DownwardDiffuse
public import Joined.Location.UniformInsertionOrder

@[expose] public section

namespace Window.Location

open Finset

private theorem abs_sub_binary {a H : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hH : H = 0 ∨ H = 1) : |a-H| = a+H-2*a*H := by
  rcases hH with rfl|rfl
  · rw [sub_zero,abs_of_nonneg ha.1]
    ring
  · rw [abs_of_nonpos (sub_nonpos.mpr ha.2)]
    ring

private theorem expectation_abs_sub_binary {Ω : Type*} (S : Finset Ω) (f H : Ω → ℝ)
    (hf : ∀ X ∈ S, f X ∈ Set.Icc (0:ℝ) 1) (hH : ∀ X ∈ S, H X = 0 ∨ H X = 1) :
    expectation S (fun X => |f X-H X|) =
      expectation S f+expectation S H-2*expectation S (fun X => f X*H X) := by
  unfold expectation
  rw [← mul_div_assoc,mul_sum,← add_div,← sub_div,← sum_add_distrib,← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun X hX => (abs_sub_binary (hf X hX) (hH X hX)).trans (by ring)

private theorem mean_expectation_sub_triangle {Ω : Type*} (S : Finset Ω) (f g h : Ω → ℝ) :
    expectation S (fun X => |f X-h X|) ≤
      expectation S (fun X => |f X-g X|)+expectation S (fun X => |g X-h X|) := by
  unfold expectation
  rw [← add_div,← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun X _ => abs_sub_le _ _ _) (Nat.cast_nonneg _)

private theorem deletion_range {l L d : ℕ} (hd : d ≤ l) (hl : l ≤ L) (f : Test l)
    (hf : ∀ X ∈ slice l d, f X ∈ Set.Icc (0:ℝ) 1)
    (X : Row L) (hX : X ∈ slice L d) :
    deletionTest d f X ∈ Set.Icc (0:ℝ) 1 := by
  let A := (slice L l).filter (fun I => X ⊆ I)
  have hA : A.card = (L-d).choose (l-d) := by
    unfold A slice
    rw [card_filter_powersetCard_subset _ _ _ (subset_univ X) (by simpa only [mem_slice.mp hX] using hd),
      card_univ,Fintype.card_fin,mem_slice.mp hX]
  have hEval (I : Row L) (hI : I ∈ A) :
      (if h : I.card = l then f (compression I h X) else 0) ∈ Set.Icc (0:ℝ) 1 := by
    have hCard := mem_slice.mp (mem_filter.mp hI).1
    rw [dite_eq_left hCard]
    apply hf _ (mem_slice.mpr _)
    rw [← card_map (I.orderEmbOfFin hCard).toEmbedding,
      map_compression I hCard X (mem_filter.mp hI).2,mem_slice.mp hX]
  have hD : (0:ℝ) < (L-d).choose (l-d) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hl d)
  unfold deletionTest
  exact ⟨div_nonneg (sum_nonneg fun I hI => (hEval I hI).1) hD.le, (div_le_iff₀ hD).2 (by
    rw [one_mul,← hA]
    simpa only [sum_const,nsmul_eq_mul,mul_one] using (sum_le_sum fun I hI => (hEval I hI).2))⟩

private theorem insertion_test_range {l L d : ℕ} (hl : l ≤ L) (H : Test L)
    (hH : ∀ X ∈ slice L d, H X ∈ Set.Icc (0:ℝ) 1) (X : Row l) (hX : X ∈ slice l d) :
    insertionTest H X ∈ Set.Icc (0:ℝ) 1 := by
  let A := (slice L l).attach
  have hCard : A.card = L.choose l := by simp [A,slice,card_powersetCard]
  have hPos : (0:ℝ) < L.choose l := by exact_mod_cast Nat.choose_pos hl
  have hEval (I : ↥(slice L l)) (hI : I ∈ A) :
      H (X.map (I.val.orderEmbOfFin (mem_slice.mp I.property)).toEmbedding) ∈ Set.Icc (0:ℝ) 1 :=
    hH _ (mem_slice.mpr ((card_map _).trans (mem_slice.mp hX)))
  unfold insertionTest
  refine ⟨div_nonneg (sum_nonneg fun I hI => (hEval I hI).1) hPos.le,(div_le_iff₀ hPos).2 ?_⟩
  rw [one_mul,← hCard]
  have h := sum_le_sum (s := A)
      (f := fun I => H (X.map (I.val.orderEmbOfFin (mem_slice.mp I.property)).toEmbedding))
      (g := fun _ => (1:ℝ)) (fun I hI => (hEval I hI).2)
  simpa only [sum_const,nsmul_eq_mul,mul_one] using h

private theorem insertion_binary_range {l L d : ℕ} (hl : l ≤ L) (H : Test L)
    (hH : ∀ X ∈ slice L d, H X = 0 ∨ H X = 1) (X : Row l) (hX : X ∈ slice l d) :
    insertionTest H X ∈ Set.Icc (0:ℝ) 1 := by
  let A := (slice L l).attach
  have hCard : A.card = L.choose l := by simp [A,slice,card_powersetCard]
  have hPos : (0:ℝ) < L.choose l := by exact_mod_cast Nat.choose_pos hl
  have hBin (I : ↥(slice L l)) (hI : I ∈ A) :
      H (X.map (I.val.orderEmbOfFin (mem_slice.mp I.property)).toEmbedding) = 0 ∨
      H (X.map (I.val.orderEmbOfFin (mem_slice.mp I.property)).toEmbedding) = 1 :=
    hH _ (mem_slice.mpr ((card_map _).trans (mem_slice.mp hX)))
  unfold insertionTest
  refine ⟨div_nonneg (sum_nonneg fun I hI => ?_) hPos.le,(div_le_iff₀ hPos).2 ?_⟩
  · rcases hBin I hI with h|h <;> norm_num [h]
  · rw [one_mul,← hCard]
    have h := sum_le_sum (s := A)
      (f := fun I => H (X.map (I.val.orderEmbOfFin (mem_slice.mp I.property)).toEmbedding))
      (g := fun _ => (1:ℝ)) (fun I hI => by
      rcases hBin I hI with h|h <;> norm_num [h])
    simpa only [sum_const,nsmul_eq_mul,mul_one] using h

/-- Pullback closeness from a larger binary test. The discrepancy with
its averaged deletion test bounds the discrepancy after uniform insertion
on the shorter mesh. -/
theorem insertion_approximation_from_deletion {l L d : ℕ} (hd : d ≤ l) (hl : l ≤ L)
    (f : Test l) (H : Test L)
    (hf : ∀ X ∈ slice l d, f X ∈ Set.Icc (0:ℝ) 1)
    (hH : ∀ X ∈ slice L d, H X = 0 ∨ H X = 1) :
    expectation (slice l d) (fun X => |f X-insertionTest H X|) ≤
      expectation (slice L d) (fun X => |deletionTest d f X-H X|) := by
  let g : Test l := insertionTest H
  have hRange := insertion_binary_range hl H hH
  have hScalar (a b : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
      |a-b| ≤ a+b-2*a*b := by
    apply abs_le.mpr
    constructor <;> nlinarith only [mul_nonneg ha.1 (sub_nonneg.mpr hb.2),
      mul_nonneg hb.1 (sub_nonneg.mpr ha.2)]
  calc
    _ ≤ expectation (slice l d) (fun X => f X+g X-2*f X*g X) := by
      unfold expectation
      exact div_le_div_of_nonneg_right
        (sum_le_sum fun X hX => (hScalar (f X) (g X) (hf X hX) (hRange X hX)).trans_eq (by ring))
        (Nat.cast_nonneg _)
    _ = expectation (slice l d) f+expectation (slice l d) g-
        2*expectation (slice l d) (fun X => f X*g X) := by
      unfold expectation
      simp only [sum_sub_distrib,sum_add_distrib,mul_assoc,← mul_sum,add_div,sub_div,mul_div_assoc]
    _ = expectation (slice L d) (fun X => |deletionTest d f X-H X|) := by
      unfold g
      rw [insertion_test_mean hd hl,mean_insert_delete_adjoint hd hl,
        expectation_abs_sub_binary _ _ _ (deletion_range hd hl f hf) hH]
      rw [deletion_test_mean hd hl]

end Window.Location

namespace Window.Location

open Finset

/-- A binary test on the larger mesh nearly survives a round trip
through the smaller mesh whenever its pullback is nearly binary. -/
theorem uniform_round_trip_binary_loss {l L d : ℕ} (hd : d ≤ l) (hl : l ≤ L)
    (H : Test L) (H₀ : Test l)
    (hH : ∀ X ∈ slice L d, H X = 0 ∨ H X = 1)
    (hH₀ : ∀ X ∈ slice l d, H₀ X = 0 ∨ H₀ X = 1) :
    expectation (slice L d) (fun X => |deletionTest d (insertionTest (n := l) H) X-H X|) ≤
      2*expectation (slice l d) (fun X => |insertionTest H X-H₀ X|) := by
  let G : Test l := insertionTest H
  have hRange := insertion_binary_range hl H hH
  let S := slice l d
  let T := slice L d
  have hE : expectation T (fun X => |deletionTest d G X-H X|) =
      2*expectation S (fun X => G X*(1-G X)) := by
    have hF := expectation_abs_sub_binary T (deletionTest d G) H (deletion_range hd hl G hRange) hH
    have hAdj : expectation T (fun X => deletionTest d G X*H X) =
        expectation S (fun X => G X*G X) := (mean_insert_delete_adjoint hd hl G H).symm
    have hG : expectation T H = expectation S G := (insertion_test_mean hd hl H).symm
    rw [hF,hAdj,hG,deletion_test_mean hd hl]
    unfold expectation
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,← sub_div,← sum_add_distrib,
      mul_sum,mul_sum,← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun X _ => by ring
  rw [hE]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold expectation
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro X hX
  have hg := hRange X hX
  rcases hH₀ X hX with h|h
  · rw [h,sub_zero,abs_of_nonneg hg.1]
    exact mul_le_of_le_one_right hg.1 (by linarith only [hg.1])
  · rw [h,abs_of_nonpos (sub_nonpos.mpr hg.2),neg_sub]
    exact mul_le_of_le_one_left (sub_nonneg.mpr hg.2) hg.2

/-- A binary test on the shorter mesh nearly survives a round trip
through the larger mesh whenever its averaged deletion test is nearly binary. -/
theorem uniform_round_trip_deletion_binary_loss {l L d : ℕ} (hd : d ≤ l) (hl : l ≤ L)
    (H : Test l) (H₀ : Test L)
    (hH : ∀ X ∈ slice l d, H X = 0 ∨ H X = 1)
    (hH₀ : ∀ X ∈ slice L d, H₀ X = 0 ∨ H₀ X = 1) :
    expectation (slice l d) (fun X => |insertionTest (deletionTest (L := L) d H) X-H X|) ≤
      2*expectation (slice L d) (fun X => |deletionTest d H X-H₀ X|) := by
  let G : Test L := deletionTest d H
  let S := slice L d
  let T := slice l d
  have hRange : ∀ X ∈ S, G X ∈ Set.Icc (0:ℝ) 1 := deletion_range hd hl H (fun X hX => by
    rcases hH X hX with h|h <;> simp [h])
  have hPull : ∀ X ∈ T, insertionTest G X ∈ Set.Icc (0:ℝ) 1 :=
    (insertion_test_range hl G hRange)
  have hE : expectation T (fun X => |insertionTest G X-H X|) =
      2*expectation S (fun X => G X*(1-G X)) := by
    have hF := expectation_abs_sub_binary T (insertionTest G) H hPull hH
    have hAdj : expectation T (fun X => insertionTest G X*H X) =
        expectation S (fun X => G X*G X) := by
      simp only [mul_comm (insertionTest G _)]
      exact mean_insert_delete_adjoint hd hl H G
    have hG : expectation T H = expectation S G := (deletion_test_mean hd hl H).symm
    rw [hF,hAdj,hG,insertion_test_mean hd hl]
    unfold expectation
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,← sub_div,← sum_add_distrib,
      mul_sum,mul_sum,← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun X _ => by ring
  rw [hE]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold expectation
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro X hX
  have hg := hRange X hX
  rcases hH₀ X hX with h|h
  · rw [h,sub_zero,abs_of_nonneg hg.1]
    exact mul_le_of_le_one_right hg.1 (by linarith only [hg.1])
  · rw [h,abs_of_nonpos (sub_nonpos.mpr hg.2),neg_sub]
    exact mul_le_of_le_one_left (sub_nonneg.mpr hg.2) hg.2


end Window.Location

namespace Window.Location

open Finset

noncomputable def testDistance {L : ℕ} (d : ℕ) (f g : Test L) : ℝ :=
  expectation (slice L d) (fun X => |f X-g X|)

theorem test_distance_triangle {L d : ℕ} (f g h : Test L) :
    testDistance d f h ≤ testDistance d f g+testDistance d g h :=
  mean_expectation_sub_triangle _ f g h

theorem insertion_test_distance_le {l L d : ℕ} (hd : d ≤ l) (hl : l ≤ L) (f g : Test L) :
    testDistance d (insertionTest (n := l) f) (insertionTest g) ≤ testDistance d f g := by
  unfold testDistance
  rw [← insertion_test_mean hd hl (fun X => |f X-g X|)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro X _
  unfold insertionTest
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_nonneg (a := (L.choose l:ℝ)) (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem deletion_test_distance_le {l L d : ℕ} (hd : d ≤ l) (hl : l ≤ L) (f g : Test l) :
    testDistance d (deletionTest (L := L) d f) (deletionTest d g) ≤ testDistance d f g := by
  unfold testDistance
  rw [← deletion_test_mean hd hl (fun X => |f X-g X|)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro X _
  unfold deletionTest
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_nonneg (a := ((L-d).choose (l-d):ℝ)) (Nat.cast_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun I hI => ?_)
  simp only [dite_eq_left (mem_slice.mp (mem_filter.mp hI).1),le_refl]

end Window.Location

namespace Window.Location

open Finset

/-- For a binary test on each mesh, both directions of the uniform
coupling have the same mean absolute disagreement. -/
theorem binary_kernel_distance_adjoint {l L d : ℕ} (hd : d ≤ l) (hl : l ≤ L)
    (f : Test l) (H : Test L)
    (hf : ∀ X ∈ slice l d, f X = 0 ∨ f X = 1)
    (hH : ∀ X ∈ slice L d, H X = 0 ∨ H X = 1) :
    testDistance d (deletionTest d f) H = testDistance d f (insertionTest H) := by
  have hf' (X : Row l) (hX : X ∈ slice l d) : f X ∈ Set.Icc (0:ℝ) 1 := by
    rcases hf X hX with h|h <;> simp [h]
  unfold testDistance
  simp_rw [abs_sub_comm (f _) (insertionTest H _)]
  rw [expectation_abs_sub_binary _ _ _ (deletion_range hd hl f hf') hH,
    expectation_abs_sub_binary _ _ _ (insertion_binary_range hl H hH) hf]
  rw [deletion_test_mean hd hl,insertion_test_mean hd hl]
  have he := mean_insert_delete_adjoint hd hl f H
  simp_rw [mul_comm (insertionTest H _)] at *
  rw [he]
  ring

end Window.Location
