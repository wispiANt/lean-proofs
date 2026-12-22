module

-- Adapted from EF.WeightedBudget (Apache-2.0). Only the general positive weight lemmas.
public import Many.Reflection
public import Many.Budget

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

end EF.Weighted
