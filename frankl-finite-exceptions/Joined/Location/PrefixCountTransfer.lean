module

public import Joined.Location.EndRankEmbedding
public import Joined.Location.InsertionApproximation
public import Joined.Location.PrefixPaymentDirection

@[expose] public section

namespace Window.Location

open Finset

/-- The first marginal of the uniform embedding coupling is the
original uniform slice. -/
theorem embedding_joint_source_mean {l L d : ℕ} (hl : l ≤ L) (f : Test l) :
    expectation (jointRows l L d) (fun z => f z.1) = expectation (slice l d) f := by
  unfold jointRows expectation
  rw [card_product,Nat.cast_mul,sum_product]
  simp only [sum_const,nsmul_eq_mul,← mul_sum]
  have hC : (0:ℝ) < (slice L l).attach.card := by
    rw [card_attach,slice,card_powersetCard,card_univ,Fintype.card_fin]
    exact_mod_cast Nat.choose_pos hl
  field_simp

/-- At the same absolute prefix width, the embedding gap has a known
mean and is nonnegative pointwise. Thus a rank cutoff transfers
except inside a band or on a large embedding gap. -/
theorem prefix_count_insertion_bound {l L d m : ℕ} (hd : d ≤ l) (hl : l ≤ L) (hm : m ≤ l)
    (μ y δ : ℝ) (hδ : 0 < δ) (hμ : |μ-y| ≤ δ/2) :
    let f : Test L := fun X => if (prefixCount m X:ℝ) ≤ μ then 1 else 0
    let g : Test l := fun X => if (prefixCount m X:ℝ) ≤ y then 1 else 0
    testDistance d (insertionTest f) g ≤
      expectation (slice l d) (fun X => if y-δ < (prefixCount m X:ℝ) ∧ (prefixCount m X:ℝ) ≤ y+δ
        then 1 else 0)+((d:ℝ)/l*m-(d:ℝ)/L*m)/(δ/2) := by
  classical
  intro f g
  let S := jointRows l L d
  let F (z : Row l × ↥(slice L l)) := (prefixCount m z.1:ℝ)
  let G (z : Row l × ↥(slice L l)) := (prefixCount m (embeddedRow z):ℝ)
  let B (Z : Row l) : ℝ := if y-δ < (prefixCount m Z:ℝ) ∧ (prefixCount m Z:ℝ) ≤ y+δ then 1 else 0
  have hIns := insertion_test_l1_le hd hl f f g
  have hF : expectation (slice L d) (fun Y => |f Y-f Y|) = 0 := by simp [expectation]
  rw [hF,zero_add] at hIns
  have hOrd (z : Row l × ↥(slice L l)) : G z ≤ F z := by
    have h := embedding_end_count_le hl hm false (z.2.val.orderEmbOfFin (mem_slice.mp z.2.property)) z.1
    change (endCount m false (embeddedRow z):ℝ) ≤ (endCount m false z.1:ℝ)
    exact_mod_cast h
  have hMean : expectation S (fun z => F z-G z) = (d:ℝ)/l*m-(d:ℝ)/L*m := by
    have he : expectation S (fun z => F z-G z) = expectation S F-expectation S G := by
      unfold expectation
      rw [sum_sub_distrib,sub_div]
    rw [he,embedding_joint_source_mean hl (fun X => (prefixCount m X:ℝ)),
      embedding_joint_mean hd hl (fun X => (prefixCount m X:ℝ))]
    exact congrArg₂ (·-·) (end_count_expectation hd hm false)
      (end_count_expectation (hd.trans hl) (hm.trans hl) false)
  have hPt (z : Row l × ↥(slice L l)) :
      |f (embeddedRow z)-g z.1| ≤ B z.1+(F z-G z)/(δ/2) := by
    have hb : 0 ≤ (F z-G z)/(δ/2) := div_nonneg (sub_nonneg.mpr (hOrd z)) (by positivity)
    have hδ' : 0 < δ/2 := by positivity
    have hμ' := abs_le.mp hμ
    change |(if G z ≤ μ then (1:ℝ) else 0)-(if F z ≤ y then 1 else 0)| ≤ _
    change _ ≤ (if y-δ < F z ∧ F z ≤ y+δ then 1 else 0)+(F z-G z)/(δ/2)
    by_cases ht : F z ≤ y-δ
    · have hG : G z ≤ μ := by linarith only [hOrd z,ht,hμ'.1,hδ]
      have hF : F z ≤ y := by linarith only [ht,hδ]
      simpa only [hG,hF,ite_true,sub_self,abs_zero,not_lt_of_ge ht,false_and,ite_false,zero_add] using hb
    · by_cases hf : F z ≤ y+δ
      · have hBand : y-δ < F z ∧ F z ≤ y+δ := ⟨lt_of_not_ge ht,hf⟩
        simp only [hBand,ite_true]
        split <;> split <;> norm_num <;> linarith
      · have hf' : ¬F z ≤ y := by linarith only [lt_of_not_ge hf,hδ]
        have hBand : ¬(y-δ < F z ∧ F z ≤ y+δ) := fun h => hf h.2
        simp only [hBand,hf',ite_false,zero_add,sub_zero]
        split
        · rw [abs_one,le_div_iff₀ hδ',one_mul]
          linarith only [‹G z ≤ μ›,lt_of_not_ge hf,hμ'.2]
        · simpa only [abs_zero] using hb
  refine hIns.trans ?_
  change expectation S (fun z => |f (embeddedRow z)-g z.1|) ≤ _
  have hp : expectation S (fun z => |f (embeddedRow z)-g z.1|) ≤
      expectation S (fun z => B z.1+(F z-G z)/(δ/2)) := by
    unfold expectation
    exact div_le_div_of_nonneg_right (sum_le_sum fun z _ => hPt z) (Nat.cast_nonneg _)
  refine hp.trans_eq ?_
  have he : expectation S (fun z => B z.1+(F z-G z)/(δ/2)) =
      expectation S (fun z => B z.1)+expectation S (fun z => F z-G z)/(δ/2) := by
    unfold expectation
    rw [sum_add_distrib,← sum_div,add_div,div_right_comm]
  rw [he,embedding_joint_source_mean hl B,hMean]

end Window.Location
