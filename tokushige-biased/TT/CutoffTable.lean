module

public import TT.Cutoff

@[expose] public section

/-! Integer upper bounds for opposite cutoffs. -/
namespace TT
open Finset Cells
noncomputable section
def grid : ℕ := 1000000
def price (n j : ℕ) := n.choose j * (441743^j * 558258^(n-j))
def bill (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => bill n j + price n j

theorem p6 : P ≤ 558258 / (grid:ℝ) :=
  bracket.2.trans (by norm_num [hi,grid])
theorem q6 : Q ≤ 441743 / (grid:ℝ) :=
  (sub_le_sub_left bracket.1 1).trans (by norm_num [lo,grid])

theorem bill_bound {n r : ℕ} (hr : r ≤ n) : cum n r ≤ bill n r / (grid:ℝ)^n := by
  induction r with
  | zero => simp [cum,bill]
  | succ r ih =>
    unfold cum
    rw [sum_range_succ,bill,Nat.cast_add,add_div]
    apply add_le_add (ih (by omega))
    unfold weightAt wt
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
      (pow_le_pow_left₀ Q_pos.le q6 r) (pow_le_pow_left₀ P_pos.le p6 (n-r))
      (pow_nonneg P_pos.le _) (by positivity)) (Nat.cast_nonneg _))
    rw [div_pow,div_pow,div_mul_div_comm,← pow_add,Nat.add_sub_of_le (show r ≤ n by omega)]
    unfold price
    push_cast
    exact le_of_eq (by ring)

def table (n m L : ℕ) : Prop := ∀ i j : Fin m, i.val+j.val ≤ n-3 →
  1000*(bill n (i.val+1)+bill n (j.val+1)) ≤ L*grid^n

instance (n m L : ℕ) : Decidable (table n m L) := by unfold table; infer_instance

theorem use_table {n m L : ℕ} (ht : table n m L) (hm : m ≤ n) :
    ∀ i < m, ∀ j < m, i+j ≤ n-3 → cum n (i+1)+cum n (j+1) ≤ L/1000 := by
  intro i hi j hj h
  apply (add_le_add (bill_bound (hi.trans_le hm)) (bill_bound (hj.trans_le hm))).trans
  rw [← add_div,div_le_div_iff₀ (by unfold grid; positivity) (by norm_num),mul_comm _ 1000]
  exact_mod_cast ht ⟨i,hi⟩ ⟨j,hj⟩ h

set_option maxHeartbeats 1000000 in
theorem seven : table 7 5 875 := by decide +kernel
theorem sevenSmall : table 7 4 737 := by decide +kernel
theorem eight : table 8 6 929 := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem higher {n : ℕ} (hl : 9 ≤ n) (hu : n ≤ 18) : table n (n-2) 1025 := by
  interval_cases n <;> decide +kernel
end
end TT
