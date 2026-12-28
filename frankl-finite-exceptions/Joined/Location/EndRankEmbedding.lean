module

public import Joined.Location.DeletionHalfspaces
public import Joined.Location.PrecisionPlacement

@[expose] public section

namespace Window.Location

open Finset LastTools

def endSegment (L B : ℕ) (right : Bool) : Row L :=
  if right then (initialSegment L (L-B))ᶜ else initialSegment L B

def endCount {L : ℕ} (B : ℕ) (right : Bool) (X : Row L) : ℕ :=
  (X ∩ endSegment L B right).card

theorem end_segment_card {L B : ℕ} (hB : B ≤ L) (right : Bool) :
    (endSegment L B right).card = B := by
  cases right
  · exact card_initialSegment hB
  · simp only [endSegment,ite_true,card_compl,Fintype.card_fin,
      card_initialSegment (Nat.sub_le _ _),Nat.sub_sub_self hB]

/-- For a fixed absolute width, embedding cannot increase the
number of ones in either end strip. -/
theorem embedding_end_count_le {l L B : ℕ} (hl : l ≤ L) (hB : B ≤ l)
    (right : Bool) (R : Fin l ↪o Fin L) (X : Row l) :
    endCount B right (X.map R.toEmbedding) ≤ endCount B right X := by
  classical
  have hEnd (x : Fin l) (hx : R x ∈ endSegment L B right) : x ∈ endSegment l B right := by
    cases right
    · have he : x.val ≤ (R x).val := by
        exact embedding_position_le R x
      have hR : (R x).val < B := mem_initialSegment.mp hx
      exact mem_initialSegment.mpr (he.trans_lt hR)
    · have he := ordered_embedding_shift_le R hl x
      have hh : L-B ≤ (R x).val := le_of_not_gt
        (fun h => mem_compl.mp hx (mem_initialSegment.mpr h))
      exact mem_compl.mpr (fun h => by
        have hx' := mem_initialSegment.mp h
        omega)
  have h : (X.map R.toEmbedding ∩ endSegment L B right) ⊆
      (X ∩ endSegment l B right).map R.toEmbedding := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp (mem_inter.mp hy).1
    exact mem_map.mpr ⟨x,mem_inter.mpr ⟨hx,hEnd x (mem_inter.mp hy).2⟩,rfl⟩
  unfold endCount
  exact (card_le_card h).trans_eq (card_map R.toEmbedding)

theorem end_count_expectation {L B d : ℕ} (hd : d ≤ L) (hB : B ≤ L) (right : Bool) :
    expectation (slice L d) (fun X => (endCount B right X:ℝ)) = (d:ℝ)/L*B := by
  let A := endSegment L B right
  let v (x : Fin L) : ℝ := if x ∈ A then 1 else 0
  have hV (X : Row L) : (endCount B right X:ℝ) = ∑ x ∈ X,v x := by
    unfold endCount v
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp_rw [hV]
  have h := smean_linear (M := (univ : Row L)) (k := d) (by simpa using hd) v
  simp only [smean_eq,expectation,slice,card_powersetCard,card_univ,Fintype.card_fin] at h ⊢
  rw [h]
  unfold v
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter,end_segment_card hB]

noncomputable def endCountCovariance {L : ℕ} (d B : ℕ) (right : Bool) (f : Test L) : ℝ :=
  expectation (slice L d) (fun X => f X*(endCount B right X:ℝ))-
    expectation (slice L d) f*expectation (slice L d) (fun X => (endCount B right X:ℝ))

/-- The covariance of the original test with an end rank changes by at
most the rank-mean displacement under uniform zero deletion. No
regression-rate estimate is needed for this comparison. -/
theorem end_count_covariance_embedding {l L B d : ℕ} (hd : d ≤ l) (hl : l ≤ L)
    (hB : B ≤ l) (right : Bool) (f : Test l)
    (hf : ∀ X ∈ slice l d, f X ∈ Set.Icc (0:ℝ) 1) :
    |endCountCovariance d B right f-
      endCountCovariance d B right (deletionTest (L := L) d f)| ≤
      (d:ℝ)/l*B-(d:ℝ)/L*B := by
  let R (X : Row l) := (endCount B right X:ℝ)
  let T (Y : Row L) := (endCount B right Y:ℝ)
  let E := expectation (slice l d) f
  let S := jointRows l L d
  let low (p : Row l × ↥(slice L l)) := R p.1
  let high (p : Row l × ↥(slice L l)) := T (embeddedRow p)
  have hGap (p : Row l × ↥(slice L l)) : 0 ≤ low p-high p := by
    have h := embedding_end_count_le hl hB right (p.2.val.orderEmbOfFin (mem_slice.mp p.2.property)) p.1
    apply sub_nonneg.mpr
    change (endCount B right (embeddedRow p):ℝ) ≤ (endCount B right p.1:ℝ)
    exact_mod_cast h
  have hM : E ∈ Set.Icc (0:ℝ) 1 := by
    unfold E expectation
    refine ⟨div_nonneg (sum_nonneg fun X hX => (hf X hX).1) (Nat.cast_nonneg _),?_⟩
    by_cases hC : 0 < (slice l d).card
    · apply (div_le_iff₀ (by exact_mod_cast hC)).2
      rw [one_mul]
      exact (sum_le_sum (g := fun _ => (1:ℝ)) (fun X hX => (hf X hX).2)).trans_eq
        (by simp)
    · have hC' : (slice l d).card = 0 := by omega
      rw [hC',Nat.cast_zero,div_zero]
      exact zero_le_one
  have hLow (a : Test l) : expectation S (fun p => a p.1) = expectation (slice l d) a := by
    unfold S jointRows expectation
    rw [card_product,Nat.cast_mul,sum_product]
    simp only [sum_const,nsmul_eq_mul,← mul_sum]
    have hC : (0:ℝ) < (slice L l).attach.card := by
      rw [card_attach,slice,card_powersetCard,card_univ,Fintype.card_fin]
      exact_mod_cast Nat.choose_pos hl
    field_simp
  have hHigh : expectation S high = expectation (slice L d) T := embedding_joint_mean hd hl T
  have hProd : expectation S (fun p => f p.1*high p) =
      expectation (slice L d) (fun Y => deletionTest d f Y*T Y) := by
    change expectation (jointRows l L d) (fun p => f p.1*T (embeddedRow p)) = _
    rw [embedding_joint_reverse_mean hd hl (fun X Y => f X*T Y)]
    unfold expectation deletionTest
    have hCard : (slice L d).card = L.choose d := by simp [slice,card_powersetCard]
    simp only [div_mul_eq_mul_div,← sum_div,div_div,hCard,mul_comm (((L-d).choose (l-d):ℕ):ℝ)]
    congr 1
    apply sum_congr rfl
    intro Y _
    have he (I : Row L) :
        (if hI : I.card = l then f (compression I hI Y)*T Y else 0) =
          (if hI : I.card = l then f (compression I hI Y) else 0)*T Y := by
      split <;> simp_all
    simp only [he,← sum_mul]
  have hCov : endCountCovariance d B right f-
      endCountCovariance d B right (deletionTest (L := L) d f) =
      expectation S (fun p => (f p.1-E)*(low p-high p)) := by
    unfold endCountCovariance
    change expectation (slice l d) (fun X => f X*R X)-E*expectation (slice l d) R-
      (expectation (slice L d) (fun X => deletionTest d f X*T X)-
        expectation (slice L d) (deletionTest d f)*expectation (slice L d) T) = _
    rw [deletion_test_mean hd hl,← hLow (fun X => f X*R X),← hLow R,← hHigh,← hProd]
    unfold expectation
    rw [← mul_div_assoc,← mul_div_assoc,← sub_div,← sub_div,← sub_div,mul_sum,mul_sum,
      ← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun p _ => by
      change _ = (f p.1-E)*(low p-high p)
      unfold E expectation low
      rw [div_eq_mul_inv]
      ring
  have hMean : expectation S (fun p => low p-high p) = (d:ℝ)/l*B-(d:ℝ)/L*B := by
    calc
      _ = expectation S low-expectation S high := by unfold expectation; rw [← sub_div,sum_sub_distrib]
      _ = _ := by
        rw [hLow R,hHigh,end_count_expectation hd hB right,end_count_expectation (hd.trans hl) (hB.trans hl) right]
  rw [hCov,← hMean]
  unfold expectation
  rw [abs_div,abs_of_nonneg (a := (S.card:ℝ)) (Nat.cast_nonneg _)]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_))
    (Nat.cast_nonneg S.card)
  have hp' : p.1 ∈ slice l d := (mem_product.mp hp).1
  rw [abs_mul,abs_of_nonneg (hGap p)]
  refine mul_le_of_le_one_left (hGap p) (abs_le.mpr ⟨?_,?_⟩)
  · linarith only [hM.2,(hf _ hp').1]
  · linarith only [hM.1,(hf _ hp').2]

end Window.Location
