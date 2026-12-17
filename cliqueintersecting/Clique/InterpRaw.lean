module
public import Clique.Pilot
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Data.Nat.Choose.Bounds
@[expose] public section
noncomputable section
open Finset
namespace Clique

private def fact (n : ℕ) := ∏ i ∈ range n, ((i:ℝ)+1)

private lemma fact_pos (n : ℕ) : 0 < fact n :=
  prod_pos fun i _ => by positivity

private lemma fact_convex (n a : ℕ) (ha : a ≤ n) :
    fact n ^ 2 ≤ fact (n-a) * fact (n+a) := by
  have e : fact n = fact (n-a) * ∏ i ∈ range a, ((↑(n-a+i):ℝ)+1) := by
    unfold fact
    rw [← prod_range_add, Nat.sub_add_cancel ha]
  unfold fact at *
  rw [prod_range_add _ n a, sq, mul_left_comm (∏ _ ∈ range (n-a), _)]
  apply mul_le_mul_of_nonneg_left _ (fact_pos n).le
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (fact_pos _).le
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro i _
  gcongr
  exact Nat.sub_le _ _

private lemma dist_prod {n : ℕ} (j : Fin n) :
    ∏ i ∈ univ.erase j, |(i.val:ℝ)-j.val| = fact j.val * fact (n-(j.val+1)) := by
  let f := fun i : ℕ => if i = j.val then (1:ℝ) else |(i:ℝ)-j.val|
  have e : (∏ i ∈ univ.erase j, |(i.val:ℝ)-j.val|) = ∏ i : Fin n, f i.val := by
    rw [← prod_erase univ (f := fun i : Fin n => f i.val) (a := j) (by simp [f])]
    apply prod_congr rfl
    intro i hi
    exact (ite_eq_right (show i.val ≠ j.val from fun h => (mem_erase.mp hi).1 (Fin.ext h))).symm
  rw [e, Fin.prod_univ_eq_prod_range f]; rw (occs := .pos [1]) [← Nat.add_sub_of_le (show j.val+1 ≤ n from j.isLt)]
  rw [
     prod_range_add, prod_range_succ]
  simp only [f, ite_true, mul_one]
  congr 1
  · unfold fact
    rw [← prod_range_reflect (fun i => (i:ℝ)+1)]
    apply prod_congr rfl
    intro i hi
    have h := mem_range.mp hi
    rw [ite_eq_right h.ne, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h.le)),
      Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  · unfold fact
    apply prod_congr rfl
    intro i _
    rw [ite_eq_right (by omega)]
    push_cast
    rw [abs_of_nonneg (by linarith)]
    ring

def rankI {n : ℕ} (i : Fin n) : ℝ := i.val + (1:ℝ)

lemma ideal_weights {n : ℕ} (j : Fin n) :
    ∏ i ∈ univ.erase j, (rankI i)^2 ≤
    2 * ∏ i ∈ univ.erase j, |(rankI i)^2 - (rankI j)^2| := by
  let s := univ.erase j
  have hp : 0 < rankI j := by unfold rankI; positivity
  have h1 : (∏ i ∈ s, rankI i) * rankI j = fact n := by
    rw [prod_erase_mul univ _ (mem_univ j)]
    exact Fin.prod_univ_eq_prod_range (fun i => (i:ℝ)+1) n
  have h2 : ((∏ i ∈ s, (rankI i + rankI j)) * (rankI j + rankI j)) * fact (j.val+1) =
      fact (n + (j.val+1)) := by
    rw [prod_erase_mul univ (fun i => rankI i + rankI j) (mem_univ j)]
    unfold fact
    rw [Nat.add_comm n, prod_range_add _ (j.val+1) n, mul_comm]
    congr 1
    rw [← Fin.prod_univ_eq_prod_range]
    apply prod_congr rfl
    intro i _
    unfold rankI
    push_cast
    ring
  have h3 : fact (j.val+1) = fact j.val * rankI j := prod_range_succ _ _
  have h4 (i : Fin n) : |(rankI i)^2 - (rankI j)^2| =
      |(i.val:ℝ)-j.val| * (rankI i + rankI j) := by
    rw [sq_sub_sq, abs_mul, abs_of_pos (show 0 < rankI i + rankI j by unfold rankI; positivity)]
    simp [rankI, mul_comm]
  simp_rw [h4]
  rw [prod_mul_distrib, dist_prod, prod_pow]
  have h := fact_convex n (j.val+1) j.isLt
  rw [← h1, ← h2, h3] at h
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  unfold s at h
  linarith only [h]
end Clique
