module

public import Joined.ClippedCutoff
public import Joined.GroupOrderStationarity

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

theorem group_stop_bounds {a : Parameters} {b : Split a} {r M : ℕ}
    (D : GroupRankTests b r M) (o : FullPartOrders b) (s t : ℕ) (u : Fin D.count) :
    D.low ≤ D.stop o s t u ∧ D.stop o s t u ≤ D.high :=
  clippedCutoff_bounds _ _ (by
    change -((r*M : ℕ) : ℤ) ≤ ((r*M : ℕ) : ℤ)
    have H : (0 : ℤ) ≤ ((r*M : ℕ) : ℤ) := Int.natCast_nonneg _
    omega) _

theorem group_stop_survival {a : Parameters} {b : Split a} {r M : ℕ}
    (D : GroupRankTests b r M) (o : FullPartOrders b) (s t : ℕ) (u : Fin D.count)
    (j : ℤ) (hj : j ∈ Icc D.low D.high)
    (hNest : ∀ j k, D.low ≤ j → j ≤ k → k ≤ D.high →
      D.pass u k (D.row o s t k) → D.pass u j (D.row o s t j)) :
    j ≤ D.stop o s t u ↔ D.pass u j (D.row o s t j) := by
  obtain ⟨hLo,hHi⟩ := mem_Icc.mp hj
  by_cases h : j = D.low
  · rw [h]
    exact iff_of_true (group_stop_bounds D o s t u).1 (Or.inl le_rfl)
  · exact clippedCutoff_survival _ _ _
      (fun k => D.pass u k (D.row o s t k)) (lt_of_le_of_ne hLo (Ne.symm h)) hHi
      (fun k hk hJ hK => hNest j k hLo hJ (mem_Ioc.mp hk).2 hK)

open Classical in
theorem group_stop_passing_probability {a : Parameters} {b : Split a} {r M : ℕ}
    (D : GroupRankTests b r M) (s t : ℕ)
    (hs : s ≤ (((univ : Row a.n) ∩ initialSegment a.n b.m).card))
    (ht : t ≤ (((univ : Row a.n) \ initialSegment a.n b.m).card))
    (hRoom : ∀ j ∈ Ioc D.low D.high,
      s+(((r*b.K : ℕ) : ℤ)+j).toNat ≤ (((univ : Row a.n) ∩ initialSegment a.n b.m).card) ∧
      t+(((r*b.g : ℕ) : ℤ)-j).toNat ≤ (((univ : Row a.n) \ initialSegment a.n b.m).card))
    (hNest : ∀ o u j k, D.low ≤ j → j ≤ k → k ≤ D.high →
      D.pass u k (D.row o s t k) → D.pass u j (D.row o s t j))
    (j : ℤ) (hj : j ∈ Icc D.low D.high) :
    (expectation univ fun o : FullPartOrders b => ∑ u, D.weight u *
      (if D.pass u j (D.row o s t j) then 1 else 0)) = groupSurvival D j := by
  unfold groupSurvival
  rw [← group_cutoff_stationary D s t hs ht hRoom]
  congr 1
  funext o
  apply sum_congr rfl
  intro u _
  simp only [group_stop_survival D o s t u j hj (hNest o u)]

open Classical in
/-- The clipped artificial first rank passes for every private
variable, so both joint laws at that rank coincide with the marginal. -/
theorem group_joint_at_bottom {a : Parameters} {b : Split a} {r₁ r₂ M : ℕ}
    (D : GroupRankTests b r₁ M) (E : GroupRankTests b r₂ M)
    (hD : ∑ u, D.weight u = 1)
    (earlier : Bool) (j : ℤ)
    (hStationary : (expectation univ fun o : FullPartOrders b => ∑ v, E.weight v *
      (if E.pass v j (E.row o (startInside b r₁ D.low) (startOutside b r₁ D.low) j) then 1 else 0)) =
        groupSurvival E j) :
    groupJoint D E earlier D.low j = groupSurvival D D.low * groupSurvival E j := by
  classical
  have hFirst : groupSurvival D D.low = 1 := by
    unfold groupSurvival groupMean expectation
    simp only [(group_stop_bounds D _ _ _ _).1,ite_true,mul_one,hD,sum_const,nsmul_eq_mul,mul_one]
    apply div_self
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (FullPartOrders b) ≠ 0)
  rw [hFirst,one_mul,← hStationary]
  unfold groupJoint
  simp only [lt_irrefl,decide_false,Bool.and_false,Bool.false_eq_true,ite_false]
  congr 1
  funext o
  have hP (u : Fin D.count) : D.pass u D.low (D.row o 0 0 D.low) := Or.inl le_rfl
  simp only [hP,true_and,mul_assoc,← mul_sum]
  rw [← sum_mul,hD,one_mul]

end WindowRanks
