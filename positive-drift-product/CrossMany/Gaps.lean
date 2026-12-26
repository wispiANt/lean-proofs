module
public import CrossMany.Last
@[expose] public section
noncomputable section
open EF EF.Weighted Finset Unequal Real
namespace CrossMany
variable {r : ℕ} {p : Fin r → ℝ} {θ ε : ℝ}

theorem H_large (hr : 2 ≤ r) (he : 0 < ε) :
    3200 ≤ H r ε ∧ 100*r^5 ≤ H r ε ∧ 10*(r:ℝ)/H r ε ≤ (min ε 1)^2/10 := by
  let a := min ε 1
  have h : 0 < a := lt_min he one_pos
  have h1 : a ≤ 1 := min_le_right _ _
  have r2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have r5 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) r2 5
  have c : 100*(r:ℝ)^5 ≤ (H r ε:ℝ)*a^2 := (div_le_iff₀ (pow_pos h 2)).mp (Nat.le_ceil _)
  have d : 100*(r:ℝ)^5 ≤ H r ε := c.trans (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ h.le h1))
  have h0 : 0 < (H r ε:ℝ) := by linarith
  refine ⟨?_,by exact_mod_cast d,?_⟩
  · exact_mod_cast (by linarith : (3200:ℝ) ≤ H r ε)
  rw [div_le_div_iff₀ h0 (by norm_num)]
  change _ ≤ a^2*_
  linarith [le_self_pow₀ (by linarith : (1:ℝ) ≤ r) (show 5 ≠ 0 by decide)]

theorem root_gaps (hr : 2 ≤ r) (he : 0 < ε) (hp : Valid p) (hd : ε ≤ drift p)
    (hx : Root p θ) :
    B p θ ≤ 1-10*(r:ℝ)/H r ε ∧
    ∀ i, rates p θ i ≤ (1-10*(r:ℝ)/H r ε)*(1-p i) := by
  let a := min ε 1
  have h : 0 < a := lt_min he one_pos
  have h1 : a ≤ 1 := min_le_right _ _
  have ad : a ≤ drift p := (min_le_left ε 1).trans hd
  have d := he.trans_le hd
  have hc : 10*(r:ℝ)/H r ε ≤ a^2/10 := (H_large hr he).2.2
  have sq : a^2 ≤ a := by nlinarith
  have bg : B p θ < 1 := (actual_upper hp hx d 1).1
  have b0 : 0 ≤ B p θ := sum_nonneg fun i _ => (rate_range (hp i) ⟨hx.1,hx.2.1⟩).1.le
  constructor
  · have l : (1+a)*B p θ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by linarith : 1+a ≤ 1+drift p) b0).trans (B_bound hp hx)
    by_cases u : B p θ ≤ 1/2
    · linarith
    nlinarith
  intro i
  have hg : a/2 ≤ 1-θ := by
    have b := root_gap hp hx d
    have u : 1/(1-θ) ≤ 2/a := by
      have j := one_div_le_one_div_of_le (mul_pos (by norm_num : (0:ℝ)<2) h)
        (mul_le_mul_of_nonneg_left ad (by norm_num : (0:ℝ) ≤ 2))
      have k : 1 + 1/(2*a) ≤ 2/a := by field_simp; linarith
      linarith
    rw [div_le_div_iff₀ (sub_pos.mpr hx.2.1) h] at u
    linarith
  let b := fun j => p j+(1-p j)*θ
  let J := univ.erase i
  have u : a ≤ ∑ j ∈ J, (1-p j) := by
    unfold drift at ad
    rw [← add_sum_erase _ _ (mem_univ i)] at ad
    unfold J
    linarith [(hp i).1]
  have eq : rates p θ i = (1-p i)*∏ j ∈ J, b j := by
    change (1-p i)*θ/b i = _
    rw [div_eq_iff (add_pos (hp i).1 (mul_pos (sub_pos.mpr (hp i).2) hx.1)).ne',
      mul_assoc,prod_erase_mul _ _ (mem_univ i),hx.2.2]
  rw [eq,mul_comm (1-p i)]
  apply mul_le_mul_of_nonneg_right _ (sub_pos.mpr (hp i).2).le
  have l : (∏ j ∈ J, b j) ≤ exp (-(a^2/2)) := by
    have e (j) : b j = 1-(1-θ)*(1-p j) := by unfold b; ring
    simp_rw [e]
    apply le_trans (Unequal.prod_exp (sub_pos.mpr hx.2.1).le (sub_le_self _ hx.1.le)
      (fun j _ => sub_lt_self 1 (hp j).1))
    exact exp_le_exp.mpr (by linarith [mul_le_mul hg u h.le (sub_pos.mpr hx.2.1).le])
  apply l.trans
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have nn : 0 ≤ 1-10*(r:ℝ)/H r ε := by linarith
  have z := mul_le_mul_of_nonneg_left (add_one_le_exp (a^2/2)) nn
  nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg a),mul_le_mul_of_nonneg_left
    (sq.trans h1) (sq_nonneg a)]


private theorem single_sum (b : Fin r → ℝ) (b0 : ∀ i, 0 < b i) (b1 : ∀ i, b i ≤ 1)
    (J : Finset (Fin r)) :
    (∏ j ∈ J, b j) * (∑ j ∈ J, (1-b j)/b j) ≤ 1-∏ j ∈ J, b j := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    rw [prod_insert hi,sum_insert hi,mul_add,mul_comm (b i),mul_assoc,
      mul_div_cancel₀ _ (b0 i).ne']
    have le : ∏ j ∈ J, b j ≤ 1 := prod_le_one₀ (fun j _ => (b0 j).le) (fun j _ => b1 j)
    linarith only [mul_le_mul_of_nonneg_left ih (b0 i).le,
      mul_nonneg (sub_nonneg.mpr (b1 i)) (sub_nonneg.mpr le)]

theorem other_rates (hp : Valid p) (hx : Root p θ) (i : Fin r) :
    ∑ j ∈ univ.erase i, rates p θ j ≤ p i := by
  let b := fun j => p j+(1-p j)*θ
  have b0 (j) : 0 < b j := add_pos (hp j).1 (mul_pos (sub_pos.mpr (hp j).2) hx.1)
  have b1 (j) : b j ≤ 1 := by
    unfold b
    linarith [mul_pos (sub_pos.mpr (hp j).2) (sub_pos.mpr hx.2.1)]
  have id (j) : (1-θ)*rates p θ j = θ*((1-b j)/b j) := by
    change (1-θ)*((1-p j)*θ/b j) = _
    rw [← mul_div_assoc,← mul_div_assoc]
    unfold b
    ring
  have a := mul_le_mul_of_nonneg_left (single_sum b b0 b1 (univ.erase i)) (b0 i).le
  rw [← mul_assoc,mul_sub,mul_prod_erase _ _ (mem_univ i),show ∏ j, b j = θ from hx.2.2] at a
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hx.2.1)
  rw [mul_sum]
  simp_rw [id]
  rw [← mul_sum]
  change _ ≤ (1-θ)*p i
  unfold b at *
  linarith
end CrossMany
