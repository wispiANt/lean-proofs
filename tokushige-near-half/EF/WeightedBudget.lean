module

public import EF.WeightedCompare

@[expose] public section
open Finset
noncomputable section
namespace EF.Weighted
variable {q : ℝ} {r n t : ℕ} {G : Fin r → Family n} {K : Fin r → ℕ}

theorem S_mono (hq : 0 < q) (n : ℕ) : Monotone (S q n) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [S_succ]
  exact le_add_of_nonneg_right (by positivity)

theorem balls_dom (hq : 0 < q) (hr : 0 < r) (hs : ∑ i, K i ≤ n-t) :
    (∏ i, S q n (K i)) ≤ M q r n t := by
  let j : Fin r := ⟨0,hr⟩
  let A := Function.update K j (n-t - ∑ i ∈ univ.erase j, K i)
  have eq : (∑ i, K i) = K j + ∑ i ∈ univ.erase j, K i :=
    (add_sum_erase _ _ (mem_univ _)).symm
  have ha : (∑ i, A i) = n-t-0 := by
    have he : (∑ i ∈ univ.erase j, A i) = ∑ i ∈ univ.erase j, K i :=
      sum_congr rfl fun i hi => Function.update_of_ne (mem_erase.mp hi).1 _ _
    rw [← add_sum_erase _ A (mem_univ j),he]
    simp only [A,Function.update_self]
    omega
  have hh := (balance_score (q := q) (t := t) (n := n) (l := 0) hq hr (by omega) A ha).1
  simp only [pow_zero,one_mul,Nat.sub_zero] at hh
  apply le_trans _ hh
  apply prod_le_prod₀ (fun _ _ => (S_pos hq _ _).le)
  intro i _
  apply S_mono hq
  by_cases hi : i = j
  · subst i
    simp only [A,Function.update_self]
    omega
  simp [A,hi]

theorem budget_increment (hw : 1 ≤ q) (hr : 0 < r) (hs : ∑ i, K i < n-t)
    (hb : M q r n t ≤ N q G) (j : Fin r) :
    1-ThreeWise.z n (K j) ≤ ThreeWise.z n (K j+1) * ∏ i, rel q (G i) (K i) := by
  let A := Function.update K j (K j+1)
  have eq {R : Type} [CommMonoid R] (f : ℕ → R) :
      (∏ i, f (A i)) = f (K j+1) * ∏ i ∈ univ.erase j, f (K i) := by
    rw [← mul_prod_erase _ (fun i => f (A i)) (mem_univ j)]
    congr 1
    · simp [A]
    exact prod_congr rfl fun i hi => by simp [A,(mem_erase.mp hi).1]
  have ha : ∑ i, A i ≤ n-t := by
    have he : (∑ i ∈ univ.erase j, A i) = ∑ i ∈ univ.erase j, K i :=
      sum_congr rfl fun i hi => Function.update_of_ne (mem_erase.mp hi).1 _ _
    rw [← add_sum_erase _ A (mem_univ j),he]
    rw [← add_sum_erase _ K (mem_univ j)] at hs
    simp only [A,Function.update_self]
    omega
  have hq : 0 < q := by linarith
  have h := (balls_dom hq hr ha).trans hb
  have hp : 0 < ∏ i, S q n (K i) := prod_pos fun _ _ => S_pos hq _ _
  unfold rel
  rw [prod_div_distrib,← mul_div_assoc,le_div_iff₀ hp]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (ThreeWise.z_nonneg _ _))
  rw [eq (S q n),← mul_prod_erase _ (fun i => S q n (K i)) (mem_univ j),
    ← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => (S_pos hq _ _).le)
  apply le_of_mul_le_mul_right _ (ThreeWise.S_pos n (K j))
  rw [mul_right_comm,← ThreeWise.z_identity (by omega)]
  linarith only [mul_le_mul_of_nonneg_left (ratio_compare hw n (K j))
    (ThreeWise.z_nonneg n (K j+1))]

end EF.Weighted
