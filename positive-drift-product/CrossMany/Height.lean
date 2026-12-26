module
public import CrossMany.Expectation
@[expose] public section
noncomputable section
open Real Finset
namespace CrossMany.Heights
variable {α : Type*} [DecidableEq α] {S : Finset α} {i : α} {b l H : ℝ}
    {D : Finset α → ℤ}

theorem tent_integer (b0 : 0 < b) (b1 : b < 1) (big : 3200 ≤ H) (hl : 1/(2*H) ≤ l)
    (j : ℤ) : tent (width b H) |exp (l*j)-1| = 0 := by
  have hp : 0 < H := by linarith
  have lp := (by positivity : 0 < 1/(2*H)).trans_le hl
  have u : 2*width b H ≤ 1/(3*H) := by
    rw [width,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have y := mul_le_mul_of_nonneg_right ((min_le_left b (1-b)).trans b1.le) hp.le
    nlinarith [mul_le_mul_of_nonneg_right big (sq_nonneg H)]
  unfold tent
  rcases lt_trichotomy j 0 with h|h|h
  · apply max_eq_left
    apply (min_le_right _ _).trans
    have a : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    have v : exp (l*j) ≤ (1/(2*H)+1)⁻¹ := by
      apply le_trans (b := exp (-l))
      · exact exp_le_exp.mpr (by nlinarith)
      rw [exp_neg]
      apply inv_anti₀ (by positivity)
      linarith [add_one_le_exp l]
    have w : 1/(3*H) ≤ 1-(1/(2*H)+1)⁻¹ := by
      field_simp
      linarith
    linarith [neg_le_abs (exp (l*j)-1)]
  · subst j
    have : 0 < width b H := div_pos (lt_min b0 (sub_pos.mpr b1)) (by positivity)
    simp [min_eq_left (show 0 ≤ 2*width b H by positivity)]
  apply max_eq_left
  apply (min_le_right _ _).trans
  have a : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have v : 1/(3*H) ≤ 1/(2*H) := one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith [le_abs_self (exp (l*j)-1),add_one_le_exp (l*j),mul_le_mul_of_nonneg_left a lp.le]

theorem height (b0 : 0 < b) (b1 : b < 1) (big : 3200 ≤ H) (hl : 1/(2*H) ≤ l)
    (h : Height S D) :
    log (moment S b l D)+tent (width b H) (deviation S b l D)/H^2 ≤
      l*avg S (gamma b l) (fun X => D X) := by
  have hp : 0 < H := by linarith
  have lp := (by positivity : 0 < 1/(2*H)).trans_le hl
  induction S using Finset.induction_on generalizing D with
  | empty =>
    simp only [moment,deviation,avg_empty,tent_integer b0 b1 big hl,log_exp,zero_div,add_zero,le_refl]
  | @insert i S hi ih =>
    let D' := fun X => D (insert i X)
    have a : Height S D := fun X hx j hj =>
      h X (hx.trans (subset_insert _ _)) j (mem_insert_of_mem hj)
    have c : Height S D' := by
      intro X hx j hj
      unfold D'
      rw [insert_comm i j]
      exact h _ (insert_subset_insert i hx) j (mem_insert_of_mem hj)
    obtain ⟨le,ub,dist⟩ := moment_step b0 b1 lp h
    have e := mix_gap b0 b1 big hl (moment_pos b0 b1 S l D) le ub
      (moment_error b0 b1 S l D) (moment_error b0 b1 S l D') dist
    unfold moment deviation
    rw [avg_insert hi,avg_insert hi,avg_insert hi]
    apply e.trans
    obtain ⟨u,v,_⟩ := comp b0 b1 big hl
    unfold mix
    have g := add_le_add (mul_le_mul_of_nonneg_left (ih a) (sub_nonneg.mpr v))
      (mul_le_mul_of_nonneg_left (ih c) u)
    apply g.trans
    exact le_of_eq (by unfold D'; ring)
end CrossMany.Heights
