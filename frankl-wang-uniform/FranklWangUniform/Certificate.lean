module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Tactic

@[expose] public section

namespace FranklWangUniform

open Finset Polynomial
open scoped fwdDiff

/-- The falling product with step 25 used after clearing denominators in the model ratio inequality. -/
def scaledFall {R : Type*} [CommRing R] (a : R) (j : ℕ) : R :=
  ∏ u ∈ range j, (a - 25 * u)

/-- The cleared numerator of the model ratio inequality for the pair `(t, i)`. -/
def ratioPolynomial {R : Type*} [CommRing R] (t i : ℕ) (l : R) : R :=
  let c : R := if t = 2 then 5 else 19
  let f : R := if t = 2 then 4 else 10
  let D := 32 * l + 4
  (c * l + 2 * f) * scaledFall (D + 25 * (l - 1)) (2 * i) -
    f * (l + 2) * ∑ b ∈ range (i + 1),
      ((t + 2 * i).choose b : R) * scaledFall (25 * (l - 1)) (2 * i - b) * scaledFall D b

private def evaluatedDifference (t i L j : ℕ) : ℤ :=
  ∑ b ∈ range (j + 1), (-1 : ℤ) ^ (j - b) * (j.choose b : ℤ) *
    ratioPolynomial t i (L + (b : ℤ))

private theorem evaluatedDifference_eq (t i L j : ℕ) :
    evaluatedDifference t i L j = Δ_[(1 : ℤ)]^[j] (ratioPolynomial t i) L := by
  rw [fwdDiff_iter_eq_sum_shift]
  simp [evaluatedDifference]

/-- The ten polynomial rows `(t, i, L)`, each checked from the starting value `L`. -/
def certificateRows : List (ℕ × ℕ × ℕ) :=
  [(2, 1, 2), (2, 2, 6), (2, 3, 22), (3, 1, 2), (3, 2, 3),
   (3, 3, 6), (3, 4, 10), (3, 5, 18), (3, 6, 41), (3, 7, 378)]

theorem certificateRows_length : (certificateRows.map fun r => 2 * r.2.1 + 2).sum = 88 := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checkedRows :
    certificateRows.all (fun (t, i, L) =>
      (List.range (2 * i + 2)).all fun j => decide (0 < evaluatedDifference t i L j)) = true := by
  decide

theorem certificate_differences {t i L j : ℕ} (hr : (t, i, L) ∈ certificateRows)
    (hj : j ≤ 2 * i + 1) : 0 < Δ_[(1 : ℤ)]^[j] (ratioPolynomial t i) L := by
  rw [← evaluatedDifference_eq]
  have h := (List.all_eq_true.mp checkedRows) (t, i, L) hr
  exact of_decide_eq_true ((List.all_eq_true.mp h) j (List.mem_range.mpr (by omega)))

private theorem scaledFall_degree (a : ℤ[X]) (ha : a.natDegree ≤ 1) (j : ℕ) :
    (scaledFall a j).natDegree ≤ j := by
  unfold scaledFall
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _u ∈ range j, 1 := sum_le_sum fun u _ => by
      have hc : (25 * (u : ℤ[X])).natDegree ≤ 1 := by
        have he : (25 * (u : ℤ[X])) = C (25 * (u : ℤ)) := by simp
        rw [he, natDegree_C]
        decide
      exact (natDegree_sub_le _ _).trans (max_le ha hc)
    _ = j := by simp

private theorem ratioPolynomial_degree (t i : ℕ) :
    (ratioPolynomial t i (X : ℤ[X])).natDegree ≤ 2 * i + 1 := by
  unfold ratioPolynomial
  dsimp only
  have dc (a : ℤ) : (C a).natDegree ≤ 1 := by simp
  have lin (a b : ℤ) : (C a * X + C b).natDegree ≤ 1 := by
    exact (natDegree_add_le _ _).trans
      (max_le (natDegree_C_mul_le _ _ |>.trans natDegree_X_le) (dc _))
  have hD : (32 * X + 4 : ℤ[X]).natDegree ≤ 1 := by simpa using lin 32 4
  have hD' : (32 * X + 4 + 25 * (X - 1) : ℤ[X]).natDegree ≤ 1 := by
    have h := lin 57 (-21)
    simp only [map_ofNat, map_neg] at h
    convert h using 1
    ring_nf
  have hL' : (25 * (X - 1) : ℤ[X]).natDegree ≤ 1 := by
    have h := lin 25 (-25)
    simp only [map_ofNat, map_neg] at h
    convert h using 1
    ring_nf
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · rw [show 2 * i + 1 = 1 + 2 * i by omega]
    apply natDegree_mul_le_of_le (m := 1) _ (scaledFall_degree _ hD' _)
    split_ifs
    · rw [show (2 * 4 : ℤ[X]) = 8 by norm_num]
      simpa using lin 5 8
    · rw [show (2 * 10 : ℤ[X]) = 20 by norm_num]
      simpa using lin 19 20
  · rw [show 2 * i + 1 = 1 + 2 * i by omega]
    apply natDegree_mul_le_of_le (m := 1) (n := 2 * i) _ (natDegree_sum_le_of_forall_le _ _ ?_)
    · split_ifs
      · have h := lin 4 8
        simp only [map_ofNat] at h
        convert h using 1
        ring_nf
      · have h := lin 10 20
        simp only [map_ofNat] at h
        convert h using 1
        ring_nf
    · intro b hb
      have hb' : b ≤ 2 * i := by have := mem_range.mp hb; omega
      have hcast : ((t + 2 * i).choose b : ℤ[X]) = C ((t + 2 * i).choose b : ℤ) := by simp
      rw [hcast, mul_assoc]
      have hp := natDegree_mul_le_of_le (scaledFall_degree _ hL' (2 * i - b))
        (scaledFall_degree _ hD b)
      rw [Nat.sub_add_cancel hb'] at hp
      exact (natDegree_C_mul_le _ _).trans hp

private theorem ratioPolynomial_eval (t i : ℕ) (x : ℤ) :
    (ratioPolynomial t i (X : ℤ[X])).eval x = ratioPolynomial t i x := by
  unfold ratioPolynomial scaledFall
  split_ifs <;> simp [eval_prod, eval_finsetSum]

theorem certificate_positive {t i L l : ℕ} (hr : (t, i, L) ∈ certificateRows)
    (hl : L ≤ l) : 0 < ratioPolynomial t i (l : ℤ) := by
  let P := ratioPolynomial t i (X : ℤ[X])
  have heval : P.eval = ratioPolynomial t i := funext (ratioPolynomial_eval t i)
  have hnonneg (j : ℕ) : 0 ≤ Δ_[(1 : ℤ)]^[j] (ratioPolynomial t i) L := by
    by_cases hj : j ≤ 2 * i + 1
    · exact (certificate_differences hr hj).le
    · rw [← heval, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
        ((ratioPolynomial_degree t i).trans_lt (by omega))]
      exact le_rfl
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hl
  push_cast
  rw [show (s : ℤ) = s • (1 : ℤ) by simp,
    shift_eq_sum_fwdDiff_iter (1 : ℤ) (ratioPolynomial t i) s (L : ℤ), ← add_sum_erase _ _ (mem_range.mpr (Nat.succ_pos s))]
  simp only [Nat.choose_zero_right, one_smul, Function.iterate_zero_apply]
  have hbase : 0 < ratioPolynomial t i (L : ℤ) := certificate_differences hr (Nat.zero_le _)
  have hsum : 0 ≤ ∑ j ∈ (range (s + 1)).erase 0,
      s.choose j • Δ_[(1 : ℤ)]^[j] (ratioPolynomial t i) L :=
    sum_nonneg fun j _ => nsmul_nonneg (hnonneg j) _
  exact add_pos_of_pos_of_nonneg hbase (by simpa only [Nat.succ_eq_add_one] using hsum)

end FranklWangUniform
