module
public import Critical.Expansion
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Finset Real
namespace Critical.Cert
variable {r : ℕ} {x y : Fin r → ℝ} {m : ℝ}

theorem prod_loss (l : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ y i) (u : ∀ i, y i ≤ 1)
    (S : Finset (Fin r)) : (∏ i ∈ S, y i)-(∏ i ∈ S, x i) ≤ ∑ i ∈ S, (y i-x i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    have w := prod_le_one₀ (s := S) (fun j _ => (l j).trans (h j)) (fun j _ => u j)
    have b := sum_nonneg (s := S) (fun j _ => sub_nonneg.mpr (h j))
    linarith only [mul_le_mul_of_nonneg_left ih (l i),
      mul_le_of_le_one_left b ((h i).trans (u i)),mul_le_of_le_one_right (sub_nonneg.mpr (h i)) w]

theorem prod_gain (hm : 0 ≤ m) (l : ∀ i, m ≤ x i) (h : ∀ i, x i ≤ y i)
    (S : Finset (Fin r)) :
    m^(S.card-1)*(∑ i ∈ S, (y i-x i)) ≤ (∏ i ∈ S, y i)-(∏ i ∈ S, x i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi,card_insert_of_notMem hi,Nat.add_sub_cancel]
    rcases S.eq_empty_or_nonempty with e|e
    · simp [e]
    have w : m^S.card ≤ ∏ j ∈ S, y j := by
      simpa using prod_le_prod₀ (s := S) (f := fun _ => m) (fun _ _ => hm)
        (g := y) (fun j _ => (l j).trans (h j))
    have a := mul_le_mul_of_nonneg_left ih hm
    rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (card_pos.mpr e)] at a
    have b := prod_le_prod₀ (s := S) (fun j _ => hm.trans (l j)) (fun j _ => h j)
    linarith only [a,mul_le_mul_of_nonneg_right (l i) (sub_nonneg.mpr b),
      mul_le_mul_of_nonneg_left w (sub_nonneg.mpr (h i))]

theorem prod_coord (l : ∀ i, 0 ≤ x i) (u : ∀ i, x i ≤ 1) (i) : (∏ j, x j) ≤ x i := by
  rw [← mul_prod_erase _ _ (mem_univ i)]
  exact mul_le_of_le_one_right (l i) (prod_le_one₀ (fun j _ => l j) (fun j _ => u j))

theorem prod_one_gain (hm : 0 ≤ m) (l : ∀ i, m ≤ x i) (i : Fin r) (d : ℝ) (hd : 0 ≤ d) :
    (∏ j, x j) + m^(r-1)*d ≤ ∏ j, Function.update x i (x i+d) j := by
  have e := prod_gain (y := Function.update x i (x i+d)) hm l (by
    intro j; by_cases z : j=i <;> simp [z,hd]) univ
  have a (j) : Function.update x i (x i+d) j - x j = if j=i then d else 0 := by
    by_cases z : j=i <;> simp [z]
  simp only [a,sum_ite_eq',mem_univ,ite_true,card_univ,Fintype.card_fin] at e
  linarith

theorem prod_abs_error (l : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (u : ∀ i, y i ∈ Set.Icc (0:ℝ) 1) :
    (∏ i, x i)-(∏ i, y i) ≤ ∑ i, |x i-y i| := by
  let z := fun i => max (x i) (y i)
  have a := prod_le_prod₀ (s := univ) (g := z) (fun i _ => (l i).1) (fun i _ => le_max_left _ _)
  refine le_trans (sub_le_sub a le_rfl) ?_
  refine le_trans (prod_loss (fun i => (u i).1) (y := z) (fun _ => le_max_right _ _)
    (fun i => max_le (l i).2 (u i).2) univ) (sum_le_sum ?_)
  intro i _
  unfold z
  rw [← max_sub_sub_right,sub_self]
  exact max_le (le_abs_self _) (abs_nonneg _)
end Critical.Cert
