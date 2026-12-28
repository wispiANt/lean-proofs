module

public import Joined.Recover.RankSplit

@[expose] public section

open Finset

namespace Window.Recover

/-- Conditional rank expectation as two successive uniform slice averages. -/
theorem rank_nested_expectation {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (k l : ℕ) (hkl : k+l=a.d) (F : Row a.n → ℝ) :
    expectation (b.rank ((k : ℤ)-b.K)) F =
      expectation (slice b.m k) (fun A =>
        expectation (slice b.N l) (fun B => F (splitRow hm A B))) := by
  have h := rank_local_sum b hm k l hkl F
  unfold expectation
  rw [h,← sum_div]
  have hc : (b.rank ((k : ℤ)-b.K)).card =
      (slice b.m k).card*(slice b.N l).card := by
    rw [rank_card b hm k l hkl,slice,slice,card_powersetCard,card_powersetCard,
      card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
  rw [hc,Nat.cast_mul,div_div,mul_comm (↑(#(slice b.N l)) : ℝ)]

theorem expect_abs_difference {Ω : Type*} (S : Finset Ω) (F G : Ω → ℝ) (E : ℝ)
    (hE : 0 ≤ E) (h : ∀ x ∈ S, |F x-G x| ≤ E) :
    |expectation S F-expectation S G| ≤ E := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa [expectation] using hE
  have hC : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
  have hh : ∑ x ∈ S, |F x-G x| ≤ (S.card : ℝ)*E := by
    simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum h)
  unfold expectation
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hC]
  apply (div_le_iff₀ hC).mpr
  exact (abs_sum_le_sum_abs _ _).trans (hh.trans_eq (mul_comm _ _))

end Window.Recover
