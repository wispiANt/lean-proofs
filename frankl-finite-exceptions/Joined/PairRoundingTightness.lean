module

public import Mathlib.Tactic
public import Joined.PairCutoffLaws

@[expose] public section

open Finset Window Filter
open scoped Topology BigOperators

namespace WindowRanks

/-- The twelfth moment assumption of §24.5 gives exactly the tightness
of the private cutoff required in §24.4. -/
theorem pair_cutoff_tight_of_twelfth_moment (D : PairCutoffSequence) (S : ℕ → ℝ)
    (hS : ∀ᶠ i in atTop, 1 ≤ S i) (hValid : ∀ᶠ i in atTop, (D.tests i).Valid)
    (hMoment : BigO (fun i => (D.tests i).average
      (fun o u => |((D.tests i).cutoff o u : ℝ)|^12)) (fun i => (S i)^12)) :
    ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ᶠ i in atTop,
      (D.tests i).average (fun o u =>
        if A*S i < |((D.tests i).cutoff o u : ℝ)| then 1 else 0) ≤ ε := by
  obtain ⟨C,hC,hC'⟩ := hMoment
  intro ε hε
  let A := 1+C/ε
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity : 0 ≤ C/ε)
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  refine ⟨A,hA₀,?_⟩
  filter_upwards [hS,hValid,hC'] with i hSi hf hMom
  let f := D.tests i
  let T (o : ChainOrders (Split.pure (D.s.params i) (D.K i))) (u : Fin f.count) :=
    |(f.cutoff o u : ℝ)|
  let e := (A*S i)^12
  have he : 0 < e := by dsimp [e]; positivity
  have hBound (o : ChainOrders (Split.pure (D.s.params i) (D.K i))) (u : Fin f.count) :
      e*(if A*S i < T o u then (1 : ℝ) else 0) ≤ (T o u)^12 := by
    split_ifs with h
    · rw [mul_one]
      exact pow_le_pow_left₀ (by positivity) h.le _
    · rw [mul_zero]
      unfold T
      positivity
  have hAvg :
      e*f.average (fun o u => if A*S i < T o u then 1 else 0) ≤
        f.average (fun o u => (T o u)^12) := by
    unfold PrivateRankTests.average Window.expectation
    rw [← mul_div_assoc]
    simp only [mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro o _
    apply sum_le_sum
    intro u _
    rw [mul_left_comm e]
    exact mul_le_mul_of_nonneg_left (hBound o u) (hf.1 u)
  have hM : f.average (fun o u => (T o u)^12) ≤ C*(S i)^12 := by
    refine (le_abs_self _).trans ?_
    simpa only [abs_of_nonneg (by positivity : 0 ≤ (S i)^12)] using hMom
  have hRate : C ≤ ε*A^12 := by
    have hA' : A ≤ A^12 := by
      calc
        A = A^1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hA (by decide : 1 ≤ 12)
    have hEq : ε*A = ε+C := by dsimp only [A]; field_simp
    linarith only [mul_le_mul_of_nonneg_left hA' hε.le,hEq,hε]
  have hFinal : C*(S i)^12 ≤ ε*e := by
    unfold e
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hRate (by positivity)
  exact le_of_mul_le_mul_left ((hAvg.trans hM).trans hFinal |>.trans_eq (mul_comm _ _)) he

end WindowRanks
