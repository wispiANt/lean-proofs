module

public import Joined.Location.PrecisionJointMoments
public import Joined.Location.PrecisionWholeKernel
public import Joined.Location.PrefixCountTransfer

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- The uniform coupling tested by one function on each marginal. -/
theorem embedding_joint_weighted_reverse {l L d : ℕ} (hd : d ≤ l) (hl : l ≤ L)
    (f : Test l) (g : Test L) :
    expectation (jointRows l L d) (fun p => f p.1*g (embeddedRow p)) =
      expectation (slice L d) (fun X => deletionTest d f X*g X) := by
  rw [embedding_joint_reverse_mean hd hl (fun X Y => f X*g Y)]
  unfold expectation deletionTest
  have hCard : (slice L d).card = L.choose d := by simp [slice,card_powersetCard]
  simp only [div_mul_eq_mul_div,← sum_div,div_div,hCard,mul_comm (((L-d).choose (l-d):ℕ):ℝ)]
  congr 1
  apply sum_congr rfl
  intro Y _
  rw [sum_mul]
  exact sum_congr rfl fun I hI => by
    rw [dite_eq_left (mem_slice.mp (mem_filter.mp hI).1),
      dite_eq_left (mem_slice.mp (mem_filter.mp hI).1)]

theorem embedding_joint_weighted_forward {l L d : ℕ} (hl : l ≤ L) (f : Test l) (g : Test L) :
    expectation (jointRows l L d) (fun p => f p.1*g (embeddedRow p)) =
      expectation (slice l d) (fun X => f X*insertionTest g X) := by
  unfold jointRows
  rw [finite_product_expectation]
  unfold insertionTest
  apply congrArg (expectation (slice l d))
  funext X
  unfold expectation
  rw [card_attach,show (slice L l).card = L.choose l by simp [slice,card_powersetCard]]
  change (∑ y ∈ (slice L l).attach, f X * g (embeddedRow (X,y)))/↑(L.choose l) = _
  rw [← mul_sum,mul_div_assoc]
  rfl

private theorem expectation_congr {α : Type*} (S : Finset α) {f g : α → ℝ}
    (h : ∀ x ∈ S, f x = g x) : expectation S f = expectation S g := by
  unfold expectation
  rw [sum_congr rfl h]

private theorem expectation_smean_slice {n d : ℕ} (f : Test n) :
    expectation (slice n d) f = smean (univ : Row n) d f := by
  simp only [smean_eq,expectation,slice,card_powersetCard]

/-- Under the independent part couplings the auxiliary row has its
uniform conditional rank law. -/
theorem precision_joint_auxiliary_mean {m' m N' N k l : ℕ}
    (hm : m' ≤ m) (hN : N ≤ N') (hk : k ≤ m') (hl : l ≤ N)
    (f : Test (m'+N')) :
    expectation (precisionJointRows m' m N' N k l) (fun p => f (precisionAuxRow p)) =
      expectation (naturalRank (m'+N') (k+l) m' k) f := by
  rw [show expectation (precisionJointRows m' m N' N k l) (fun p => f (precisionAuxRow p)) =
      expectation (jointRows m' m k)
        (fun z => expectation (jointRows N N' l) (fun w => f (joinParts z.1 (embeddedRow w)))) from
      finite_product_expectation _ _ _]
  have h (z : Row m' × ↥(slice m m')) :
      expectation (jointRows N N' l) (fun w => f (joinParts z.1 (embeddedRow w))) =
      expectation (slice N' l) (fun Y => f (joinParts z.1 Y)) := embedding_joint_mean hl hN (fun Y => f (joinParts z.1 Y))
  simp_rw [h]
  rw [embedding_joint_source_mean hm (fun X => expectation (slice N' l) (fun Y => f (joinParts X Y)))]
  simp_rw [expectation_smean_slice]
  exact (local_rank_mean (m := m') (k := k) (l := l) f).symm

/-- The other marginal of the auxiliary coupling is the original row
at exactly the same rank offset. -/
theorem precision_joint_original_mean {m' m N' N k l : ℕ}
    (hm : m' ≤ m) (hN : N ≤ N') (hk : k ≤ m') (hl : l ≤ N)
    (f : Test (m+N)) :
    expectation (precisionJointRows m' m N' N k l) (fun p => f (precisionOriginalRow p)) =
      expectation (naturalRank (m+N) (k+l) m k) f := by
  rw [show expectation (precisionJointRows m' m N' N k l) (fun p => f (precisionOriginalRow p)) =
      expectation (jointRows m' m k)
        (fun z => expectation (jointRows N N' l) (fun w => f (joinParts (embeddedRow z) w.1))) from
      finite_product_expectation _ _ _]
  have h (z : Row m' × ↥(slice m m')) :
      expectation (jointRows N N' l) (fun w => f (joinParts (embeddedRow z) w.1)) =
      expectation (slice N l) (fun Y => f (joinParts (embeddedRow z) Y)) :=
    embedding_joint_source_mean (d := l) hN (fun Y => f (joinParts (embeddedRow z) Y))
  simp_rw [h]
  rw [embedding_joint_mean hk hm (fun X => expectation (slice N l) (fun Y => f (joinParts X Y)))]
  simp_rw [expectation_smean_slice]
  exact (local_rank_mean (m := m) (k := k) (l := l) f).symm

/-- Weighting by the original family test realizes the auxiliary
conditional likelihood exactly on the joint slice. -/
theorem precision_joint_weighted_mean {m' m N' N k l : ℕ}
    (hm : m' ≤ m) (hN : N ≤ N') (hk : k ≤ m') (hl : l ≤ N)
    (f : Test (m+N)) (A : Test (m'+N')) :
    expectation (precisionJointRows m' m N' N k l)
      (fun p => f (precisionOriginalRow p)*A (precisionAuxRow p)) =
      expectation (naturalRank (m'+N') (k+l) m' k) (fun X => auxiliaryTest f X*A X) := by
  let I := jointRows m' m k
  let T := slice N' l
  let F (z : Row m' × ↥(slice m m')) (Y : Row N') :=
    deletionTest l (fun X => f (joinParts (embeddedRow z) X)) Y*A (joinParts z.1 Y)
  have h₁ : expectation (precisionJointRows m' m N' N k l)
      (fun p => f (precisionOriginalRow p)*A (precisionAuxRow p)) =
      expectation I (fun z => expectation T (F z)) := by
    unfold precisionJointRows precisionOriginalRow precisionAuxRow
    rw [finite_product_expectation]
    apply expectation_congr
    intro z _
    exact embedding_joint_weighted_reverse hl hN (fun X => f (joinParts (embeddedRow z) X))
      (fun Y => A (joinParts z.1 Y))
  have h₂ : expectation I (fun z => expectation T (F z)) =
      expectation T (fun Y => expectation I (fun z => F z Y)) := by
    rw [← finite_product_expectation I T (fun p => F p.1 p.2),finite_product_expectation_reverse]
  have h₃ (Y : Row N') :
      expectation I (fun z => F z Y) =
      expectation (slice m' k) (fun X => A (joinParts X Y)*
        insertionTest (fun Z => deletionTest l (fun W => f (joinParts Z W)) Y) X) := by
    unfold F
    simp_rw [mul_comm (deletionTest l _ Y)]
    exact embedding_joint_weighted_forward hm (fun X => A (joinParts X Y))
      (fun Z => deletionTest l (fun W => f (joinParts Z W)) Y)
  rw [h₁,h₂]
  simp_rw [h₃]
  rw [← finite_product_expectation T (slice m' k)
    (fun p => A (joinParts p.2 p.1)*insertionTest
      (fun Z => deletionTest l (fun W => f (joinParts Z W)) p.1) p.2),
    finite_product_expectation_reverse]
  unfold T
  simp_rw [expectation_smean_slice]
  unfold naturalRank
  rw [local_rank_mean]
  apply smean_congr
  intro X _ hX
  apply smean_congr
  intro Y _ hY
  simp only [auxiliaryTest,first_part_join,last_part_join,hY,hl,ite_true,splitKernel]
  ring

end Window.Location
