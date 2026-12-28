module

public import Joined.CentralPairMoments
public import Joined.PrivateGroupCutoff

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The private coin average on two independently ordered rows. -/
noncomputable def independentPrivatePairMean {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L)
    (F : (ChainOrders b × ChainOrders b) → Fin f.count → Fin f.count → ℝ) : ℝ :=
  Last.Lev.realExpect univ (fun o => ∑ u, ∑ v, f.weight u*f.weight v*F o u v)

/-- The actual independent pair average is the product of the two
finite one-row experiments. -/
theorem independent_private_pair_iterated {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L)
    (F : (ChainOrders b × ChainOrders b) → Fin f.count → Fin f.count → ℝ) :
    independentPrivatePairMean f F =
      f.average (fun o u => f.average (fun p v => F (o,p) u v)) := by
  unfold independentPrivatePairMean PrivateRankTests.average Window.expectation
  change (𝔼 o : ChainOrders b × ChainOrders b, ∑ u, ∑ v, f.weight u*f.weight v*F o u v) = _
  rw [← univ_product_univ,expect_product,← expect_eq_sum_div_card]
  apply expect_congr rfl
  intro o _
  simp only [expect_sum_comm,← expect_eq_sum_div_card,← mul_expect,mul_assoc]
  simp only [mul_sum]

theorem independent_private_pair_first {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (F : ChainOrders b → Fin f.count → ℝ) :
    independentPrivatePairMean f (fun o u _ => F o.1 u) = f.average F := by
  rw [independent_private_pair_iterated]
  have h (x : ℝ) : f.average (fun _ _ => x) = x := by
    unfold PrivateRankTests.average Window.expectation
    rw [← expect_eq_sum_div_card]
    simp only [← sum_mul,hf.2.1,one_mul,expect_const univ_nonempty]
  simp only [h]

theorem independent_private_pair_second {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (F : ChainOrders b → Fin f.count → ℝ) :
    independentPrivatePairMean f (fun o _ v => F o.2 v) = f.average F := by
  rw [independent_private_pair_iterated]
  unfold PrivateRankTests.average Window.expectation
  rw [← expect_eq_sum_div_card]
  simp only [← sum_mul,hf.2.1,one_mul,expect_const univ_nonempty]

theorem independent_private_pair_multiply {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (F G : ChainOrders b → Fin f.count → ℝ) :
    independentPrivatePairMean f (fun o u v => F o.1 u*G o.2 v) = f.average F*f.average G := by
  rw [independent_private_pair_iterated]
  unfold PrivateRankTests.average Window.expectation
  have h (o : ChainOrders b) (u : Fin f.count) :
      (∑ p : ChainOrders b, ∑ v, f.weight v*(F o u*G p v))/
          (univ : Finset (ChainOrders b)).card =
        F o u*((∑ p : ChainOrders b, ∑ v, f.weight v*G p v)/
          (univ : Finset (ChainOrders b)).card) := by
    simp only [mul_left_comm (f.weight _) (F _ _),← mul_sum,mul_div_assoc]
  simp_rw [h,← mul_assoc,← sum_mul]
  ring

theorem private_independent_group_mean_eq {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n) (φ : ℤ → ℝ) :
    independentGroupMean (privateGroupTests f) (privateGroupTests f) φ =
      independentPrivatePairMean f (fun o u v => φ (f.cutoff o.1 u+f.cutoff o.2 v)) := by
  rw [independentGroupMean,private_group_mean_eq _ hf hm,independent_private_pair_iterated]
  simp only [private_group_mean_eq _ hf hm]

end WindowRanks
