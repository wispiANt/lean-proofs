module

public import TokThreshold.Reflection
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section

/-! Exact summation for the two-stage choice U at bias 2u and X uniform in U.
The joint atom is u^|U| (1-2u)^(m-|U|) when X ⊆ U. -/
open Finset EF
namespace TokThreshold
variable {m s : ℕ} {H : Family m}

theorem aboveSum (a b : ℝ) (X U : PointSet m) (h : X ⊆ U) :
    (∑ Y ∈ U.powerset with X ⊆ Y, a^Y.card*b^(U.card-Y.card)) =
    a^X.card*(a+b)^(U.card-X.card) := by
  induction U using Finset.induction_on generalizing X with
  | empty =>
    have : X = ∅ := by simpa using h
    subst X
    simp
  | @insert i U hi ih =>
    rw [sum_filter, sum_powerset_insert hi, card_insert_of_notMem hi]
    have fresh (Y : PointSet m) (hy : Y ∈ U.powerset) : i ∉ Y :=
      fun hx => hi (mem_powerset.mp hy hx)
    by_cases hx : i ∈ X
    · have sub : X.erase i ⊆ U := by
        intro j hj
        exact (mem_insert.mp (h (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
      rw [sum_eq_zero (fun Y hy => if_neg (fun hxy => fresh Y hy (hxy hx))), zero_add]
      have he : X.card = (X.erase i).card + 1 := (card_erase_add_one hx).symm
      rw [he, Nat.add_sub_add_right, pow_succ, mul_right_comm, ← ih _ sub,
        sum_filter, sum_mul]
      refine sum_congr rfl fun Y hy => ?_
      have iff : X ⊆ insert i Y ↔ X.erase i ⊆ Y := by
        constructor
        · intro hxy j hj
          exact (mem_insert.mp (hxy (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
        · intro hs
          exact (insert_erase hx) ▸ insert_subset_insert i hs
      simp only [iff]
      rw [card_insert_of_notMem (fresh Y hy), Nat.add_sub_add_right, pow_succ]
      split <;> ring
    · have sub : X ⊆ U := by
        intro j hj
        exact (mem_insert.mp (h hj)).resolve_left (fun he => hx (he ▸ hj))
      have le := card_le_card sub
      rw [show U.card+1-X.card = U.card-X.card+1 by omega, pow_succ, ← mul_assoc,
        ← ih _ sub, sum_filter, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun Y hy => ?_
      have iff : X ⊆ insert i Y ↔ X ⊆ Y :=
        ⟨fun hxy j hj => (mem_insert.mp (hxy hj)).resolve_left (fun he => hx (he ▸ hj)),
          fun hxy => hxy.trans (subset_insert _ _)⟩
      have le' := card_le_card (mem_powerset.mp hy)
      simp only [iff]
      rw [card_insert_of_notMem (fresh Y hy), Nat.add_sub_add_right,
        show U.card+1-Y.card = U.card-Y.card+1 by omega, pow_succ, pow_succ]
      split <;> ring

theorem marginal (u : ℝ) (X : PointSet m) :
    (∑ U : PointSet m with X ⊆ U, u^U.card*(1-2*u)^(m-U.card)) =
    u^X.card*(1-u)^(m-X.card) := by
  simpa only [powerset_univ, card_univ, Fintype.card_fin,
    show u+(1-2*u) = 1-u by ring] using aboveSum u (1-2*u) X univ (subset_univ _)

theorem marginalMoment (u : ℝ) (X : PointSet m) :
    (1-u) * (∑ U : PointSet m with X ⊆ U,
      u^U.card*(1-2*u)^(m-U.card)*(U.card : ℝ)) =
    u^X.card*(1-u)^(m-X.card) * (X.card*(1-u) + ((m:ℝ)-X.card)*u) := by
  let w := fun U : PointSet m => u^U.card*(1-2*u)^(m-U.card)
  let V := univ.filter fun U : PointSet m => X ⊆ U
  have split : (∑ U ∈ V, w U * (U.card : ℝ)) =
      (∑ U ∈ V, w U) * X.card +
      ∑ i ∈ (univ \ X), ∑ U : PointSet m with insert i X ⊆ U, w U := by
    have he (i : Fin m) : (univ.filter fun U : PointSet m => insert i X ⊆ U) =
        V.filter fun U => i ∈ U := by
      ext; simp [V, insert_subset_iff, and_comm]
    simp_rw [he, sum_filter]
    rw [sum_comm (s := univ \ X), sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun U hu => ?_
    have sub := (mem_filter.mp hu).2
    have h : ((univ \ X).filter fun i => i ∈ U) = U \ X := by
      ext; simp [and_comm]
    rw [← sum_filter, h, sum_const, nsmul_eq_mul, card_sdiff_of_subset sub,
      Nat.cast_sub (card_le_card sub)]
    ring
  change (1-u) * (∑ U ∈ V, w U * (U.card : ℝ)) = _
  rw [split, mul_add, mul_sum]
  have he (i : Fin m) (hi : i ∈ univ \ X) :
      (1-u)*(∑ U : PointSet m with insert i X ⊆ U, w U) =
        u^X.card*(1-u)^(m-X.card)*u := by
    unfold w
    have h := (mem_sdiff.mp hi).2
    have ht := card_le_univ (insert i X)
    rw [card_insert_of_notMem h, Fintype.card_fin] at ht
    rw [marginal, card_insert_of_notMem h, pow_succ,
      show m-X.card = m-(X.card+1)+1 by omega, pow_succ (1-u)]
    ring
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul, card_sdiff_of_subset (subset_univ X),
    card_univ, Fintype.card_fin, Nat.cast_sub (by simpa using card_le_univ X)]
  unfold V w
  rw [marginal]
  ring

noncomputable def excess (s : ℕ) (H : Family m) (u : ℝ) : ℝ :=
  ∑ X ∈ H, u^X.card*(1-u)^(m-X.card)*((X.card : ℝ)-m*u-s*(1-u))

theorem excess_nonneg (inc : Increasing H) (pair : Pair s H) (u : ℝ)
    (hu : 0 < u) (hh : u ≤ 1/2) : 0 ≤ excess s H u := by
  let w := fun U : PointSet m => u^U.card*(1-2*u)^(m-U.card)
  have avg : 0 ≤ (1-u) * ∑ U : PointSet m, w U *
      (∑ X ∈ H with X ⊆ U, (2*(X.card : ℝ) - U.card - s)) := by
    refine mul_nonneg (by linarith) (sum_nonneg fun U _ => mul_nonneg ?_ (halfMoment inc pair U))
    exact mul_nonneg (pow_nonneg hu.le _) (pow_nonneg (by linarith) _)
  simp_rw [sum_filter, mul_sum, mul_ite_zero] at avg
  rw [sum_comm] at avg
  refine avg.trans_eq ?_
  unfold excess
  refine sum_congr rfl fun X _ => ?_
  rw [← sum_filter, ← mul_sum]
  have he (U : PointSet m) : w U * (2*(X.card : ℝ) - U.card - s) =
      w U * (2*(X.card : ℝ)-s) - w U * U.card := by ring
  simp_rw [he]
  rw [sum_sub_distrib, ← sum_mul, mul_sub]
  unfold w
  rw [marginalMoment, marginal]
  ring
end TokThreshold
