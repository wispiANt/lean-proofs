module

public import FW.Shortfall

@[expose] public section

/-! Translating binomial mass bounds to the integer shortfall tests. -/
namespace FW.Cells
open Finset
noncomputable section
variable {n k : ℕ}

theorem factorial_eq (i : ℕ) : fact i = i.factorial := by
  induction i with
  | zero => rfl
  | succ i ih => rw [fact,ih,Nat.factorial_succ]

theorem ceil_val {x d : ℕ} (hd : 0 < d) :
    (x:ℝ)/((S:ℝ)^d) ≤ val (up x (S^(d-1))) := by
  have hs := S_pos
  have h : (x:ℝ) ≤ (up x (S^(d-1)):ℝ)*(S:ℝ)^(d-1) := by
    exact_mod_cast ceil_mul x (pow_pos (show 0 < S by decide) (d-1))
  unfold val
  rw [div_le_div_iff₀ (by positivity) hs]
  conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ]
  simpa only [Nat.add_sub_cancel,mul_assoc] using mul_le_mul_of_nonneg_right h hs.le

theorem floor_val (x d : ℕ) (hd : 0 < d) :
    val (x/S^(d-1)) ≤ (x:ℝ)/((S:ℝ)^d) := by
  have hs := S_pos
  have h := floor_mul x (S^(d-1))
  rw [Nat.cast_pow] at h
  unfold val
  rw [div_le_div_iff₀ hs (by positivity)]
  have he : (S:ℝ)^d = S^(d-1)*(S:ℝ) := by rw [← pow_succ,Nat.sub_add_cancel hd]
  rw [he,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h hs.le

theorem weight_bound (hn : 0 < n) (hk : k ≤ n) :
    (n.choose k:ℝ)*wt n k ≤ val (w n k) := by
  unfold w
  simp only [factorial_eq,← Nat.choose_eq_factorial_div_factorial hk]
  apply le_trans _ (ceil_val hn)
  have hq : Q ≤ val (S-p) := by
    rw [show S-p=q+1 by decide]
    exact q_bracket.2
  have h := mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ Q_pos.le hq k)
    (pow_le_pow_left₀ P_pos.le critical_bracket.2 (n-k)) (pow_nonneg P_pos.le _)
    (pow_nonneg (val_nn _) _)) (Nat.cast_nonneg (α := ℝ) (n.choose k))
  apply h.trans
  unfold val
  rw [div_pow,div_pow,div_mul_div_comm,← pow_add,Nat.add_sub_of_le hk,← mul_div_assoc]
  push_cast
  rw [mul_assoc]

theorem min_mass_le (hn : 2 ≤ n) : val (minimumMass n) ≤ P^(n-1) := by
  apply le_trans _ (pow_le_pow_left₀ (val_nn _) critical_bracket.1 (n-1))
  unfold val minimumMass
  rw [div_pow,← Nat.cast_pow]
  exact floor_val (p^(n-1)) (n-1) (by omega)

theorem hit_bound (hn : 0 < n) (h : n ≠ 28) : val (hit n) ≤ Q*P^(n-1) := by
  rw [hit,ite_eq_right h]
  apply (floor_val _ n hn).trans
  apply le_trans _ (mul_le_mul q_bracket.1 (pow_le_pow_left₀ (val_nn _)
    critical_bracket.1 (n-1)) (pow_nonneg (val_nn _) _) Q_pos.le)
  unfold val
  rw [div_pow,div_mul_div_comm,← pow_succ',Nat.sub_add_cancel hn]
  push_cast
  exact le_rfl

theorem cost_bound (hn : 0 < n) (k i : ℕ) (hi : i ≤ n) :
    (∑ j ∈ range i, (n.choose j:ℝ)*wt n j*((k-j:ℕ):ℝ)) ≤ val (cost n k i) := by
  induction i with
  | zero => simp [cost,val]
  | succ i ih =>
    rw [sum_range_succ,cost,val_add]
    apply add_le_add (ih (by omega))
    apply (mul_le_mul_of_nonneg_right (weight_bound hn (show i ≤ n by omega))
      (Nat.cast_nonneg (α := ℝ) (k-i))).trans
    unfold val
    rw [div_mul_eq_mul_div,Nat.cast_mul]

theorem bound_le {t c : ℕ} {M a : ℝ} (hn : 0 < n) (ht : 0 < t)
    (ha : 0 ≤ a) (hm : val t ≤ M) (hc : k*M ≤ n*(a*M) + val c) :
    val (bound n t k c) ≤ a := by
  by_cases hh : c ≤ k*t
  · have hp : (0:ℝ) < t*n := by positivity
    have h1 : (k:ℝ)*val t ≤ n*(a*val t) + val c := by
      rcases le_total (k:ℝ) (n*a) with h|h
      · linarith only [mul_le_mul_of_nonneg_right h (val_nn t),val_nn c]
      linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hm),hc]
    have hs := S_pos
    unfold val at h1
    field_simp at h1
    have h2 := floor_mul ((k*t-c)*S) (t*n)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hh,Nat.cast_mul] at h2
    unfold val bound
    rw [div_le_iff₀ hs]
    apply le_of_mul_le_mul_right _ hp
    linarith only [h2,mul_le_mul_of_nonneg_right h1 hs.le]
  simp [bound,Nat.sub_eq_zero_of_le (le_of_not_ge hh),val,ha]

theorem ordinary_rank {N : ℕ} {F : Family (N+1)} (hr : Right F) (hn : 0 < n)
    (hl : n ≤ N+1) (hk : k ≤ n) {M a : ℝ} (ha : 0 ≤ a)
    (hm : M ≤ mass Q F) (he : degree F (Fin.last N) = a*M)
    {t : ℕ} (ht : 0 < t) (ht' : val t ≤ M) :
    val (bound n t k (cost n k k)) ≤ a := by
  obtain ⟨C,_,hC⟩ := exists_subset_card_eq (s := (univ : PointSet (N+1)))
    (show n ≤ univ.card by simpa using hl)
  have h := shortfall C k hr
  rw [hC,he] at h
  apply bound_le hn ht ha ht'
  exact (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg k)).trans
    (h.trans (add_le_add le_rfl (cost_bound hn k k hk)))

end
end FW.Cells
