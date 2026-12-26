module
public import KSUlocalNear
@[expose] public section
namespace ULocal
open Finset
noncomputable section

def toll (D : ℝ) (i : ℕ) := Real.exp (if i < 2 then -D else 0)

theorem toll_est {D z : ℝ} (hz : 0 < z) (hD : Real.exp (-D) ≤ z^3) (q : ℕ) :
    ∑ i : Fin q, toll D i * (z^i.val / i.val.factorial) ≤
      z^2 / 2 * Real.exp (3*z) := by
  let f (i : ℕ) := toll D i * (z^i/i.factorial)
  have nn (i : ℕ) : 0 ≤ f i := by unfold f toll; positivity
  rw [Fin.sum_univ_eq_sum_range f]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (show q ≤ 2+q by omega))
    (fun i _ _ => nn i)) ?_
  rw [sum_range_add]
  have init : ∑ i ∈ range 2, f i ≤ z^3 * Real.exp z := by
    refine le_trans ?_ (mul_le_mul hD (Real.add_one_le_exp z) (by positivity) (by positivity))
    simp [sum_range_succ,f,toll]
    exact le_of_eq (by ring)
  have tail : ∑ i ∈ range q, f (2+i) ≤ z^2 / 2 * Real.exp z := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hz.le q)
      (show (0:ℝ) ≤ z^2/2 by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have a : 2 * i.factorial ≤ (2+i).factorial := by
      rw [Nat.add_comm,Nat.factorial_succ,Nat.factorial_succ,← mul_assoc]
      exact Nat.mul_le_mul_right _ (by nlinarith)
    have p : (0:ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos _
    have b : (2:ℝ)*i.factorial ≤ (2+i).factorial := by exact_mod_cast a
    simp only [f,toll,ite_eq_right (show ¬ 2+i < 2 by omega),Real.exp_zero,one_mul,pow_add]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) b).trans (le_of_eq (by ring))
  refine (add_le_add init tail).trans ?_
  rw [show 3*z=2*z+z by ring,Real.exp_add,← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (le_trans (le_of_eq (by ring : z^3 + z^2/2 = z^2/2*(2*z+1)))
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))) (by positivity)

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def rawProfile (w : B → A) (a : A) : Fin (Fintype.card B+1) :=
  ⟨freq w a, Nat.lt_succ_of_le (Fintype.card_subtype_le _)⟩

theorem weighted_words {z D r : ℝ} (hz : 0 < z) (hD : Real.exp (-D) ≤ z^3)
    (W : Finset (B → A)) (h : ∀ w ∈ W, Real.exp (-r) ≤ ∏ a, toll D (freq w a)) :
    (W.card : ℝ) * z^(Fintype.card B) ≤
      (Fintype.card B).factorial * (z^2 / 2 * Real.exp (3*z))^(Fintype.card A) *
        Real.exp r := by
  let q := Fintype.card B
  let cost (i : Fin (q+1)) : ℝ := toll D i * (z^i.val/i.val.factorial)
  have pos (i : Fin (q+1)) : 0 ≤ cost i := by unfold cost toll; positivity
  have bound : (∑ i, cost i)^(Fintype.card A) ≤
      (z^2 / 2 * Real.exp (3*z))^(Fintype.card A) :=
    pow_le_pow_left₀ (sum_nonneg (fun i _ => pos i)) (toll_est hz hD (q+1)) _
  rw [← div_le_iff₀ (Real.exp_pos _),div_eq_mul_inv,← Real.exp_neg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _))
  have factor : (∑ i, cost i)^(Fintype.card A) =
      ∑ x : A → Fin (q+1), ∏ a, cost (x a) := by
    simpa only [prod_const,card_univ] using
      Fintype.prod_sum (κ := fun _ : A => Fin (q+1)) (fun _ i => cost i)
  rw [factor,mul_sum,mul_assoc,← nsmul_eq_mul,← sum_const,← Finset.sum_fiberwise W rawProfile]
  apply sum_le_sum
  intro x _
  let d (a : A) := (x a).val
  let T := W.filter fun w => rawProfile w = x
  have spec : ∀ w ∈ T, ∀ a, freq w a = d a := by
    intro w hw a
    unfold d
    rw [← (mem_filter.mp hw).2]
    rfl
  rw [sum_const,nsmul_eq_mul]
  by_cases ht : T.Nonempty
  swap
  · rw [show (W.filter fun w => rawProfile w = x) = ∅ from not_nonempty_iff_eq_empty.mp ht]
    simp only [card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun _ _ => pos _)
  obtain ⟨w,hw⟩ := ht
  have tot : ∑ a, d a = q := by simp_rw [← spec w hw]; exact freq_sum _
  change (T.card : ℝ)*(z^q * Real.exp (-r)) ≤
    q.factorial * ∏ a, toll D (d a) * (z^(d a) / (d a).factorial)
  have htoll := h w (mem_filter.mp hw).1
  simp_rw [spec w hw] at htoll
  rw [prod_mul_distrib,prod_div_distrib,prod_pow_eq_pow_sum,tot,
    ← mul_div_assoc,← mul_div_assoc,le_div_iff₀]
  · have hb : (T.card : ℝ) * (∏ a, ((d a).factorial : ℝ)) ≤ q.factorial := by
      exact_mod_cast profile_count T d spec
    have v := mul_le_mul hb (mul_le_mul_of_nonneg_right htoll (pow_nonneg hz.le q))
      (by positivity) (by positivity)
    linarith only [v]
  exact prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
end
end ULocal
