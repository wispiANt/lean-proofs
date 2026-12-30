module
public import Rainbow.Bridge
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Rainbow
open Classical Finset Real
variable {I Y : Type}

def meanFactor (p x : ℝ) := (1-p) + p*x

theorem select_products (R : Finset I) (U : Finset Y) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (f g : I → Y → ℝ) (a b : I → ℝ) :
    ∃ D ⊆ U, (∑ i ∈ R, ((a i * ∏ y ∈ D, f i y) + (b i * ∏ y ∈ D, g i y))) ≤
      ∑ i ∈ R, ((a i * ∏ y ∈ U, meanFactor p (f i y)) +
        (b i * ∏ y ∈ U, meanFactor p (g i y))) := by
  induction U using Finset.induction_on generalizing a b with
  | empty => exact ⟨∅,Subset.rfl,le_of_eq (by simp)⟩
  | @insert y U hy ih =>
    let v := fun (a b : I → ℝ) => ∑ i ∈ R, ((a i * ∏ z ∈ U, meanFactor p (f i z)) +
      (b i * ∏ z ∈ U, meanFactor p (g i z)))
    let c := fun i => a i * f i y
    let d := fun i => b i * g i y
    have eq : (∑ i ∈ R, ((a i * ∏ z ∈ insert y U, meanFactor p (f i z)) +
        (b i * ∏ z ∈ insert y U, meanFactor p (g i z)))) =
        (1-p) * v a b + p * v c d := by
      unfold v
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [prod_insert hy,prod_insert hy]
      unfold c d meanFactor
      ring
    rw [eq]
    rcases le_total (v a b) (v c d) with h | h
    · obtain ⟨D,hs,hd⟩ := ih a b
      exact ⟨D,hs.trans (subset_insert _ _),hd.trans
        (show v a b ≤ _ by nlinarith [mul_le_mul_of_nonneg_left h hp])⟩
    · obtain ⟨D,hs,hd⟩ := ih c d
      refine ⟨insert y D,insert_subset_insert _ hs,?_⟩
      have hn : y ∉ D := fun h => hy (hs h)
      simp only [prod_insert hn,← mul_assoc]
      exact hd.trans (show v c d ≤ _ by nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hp')])

theorem select_powers (R : Finset I) (U : Finset Y) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (F G : I → Finset Y) (a : I → ℝ) :
    ∃ D ⊆ U, (∑ i ∈ R, ((a i * exp ((D ∩ F i).card : ℝ)) + (0:ℝ)^(D ∩ G i).card)) ≤
      ∑ i ∈ R, ((a i * (meanFactor p (exp 1))^(U ∩ F i).card) +
        (1-p)^(U ∩ G i).card) := by
  obtain ⟨D,hs,h⟩ := select_products R U p hp hp'
    (fun i y => if y ∈ F i then exp 1 else 1)
    (fun i y => if y ∈ G i then 0 else 1) a (fun _ => 1)
  have fac (t : Prop) [Decidable t] (z : ℝ) :
      meanFactor p (if t then z else 1) = if t then meanFactor p z else 1 := by
    split <;> simp [meanFactor]
  have zero : meanFactor p 0 = 1-p := by simp [meanFactor]
  have ep (n : ℕ) : exp 1 ^ n = exp n := by rw [← exp_nat_mul,mul_one]
  simp only [fac,zero,prod_ite_mem,prod_const,one_mul,ep] at h
  exact ⟨D,hs,h⟩

theorem exp_large {d : ℝ} (hd : 65 ≤ d) : d^2 ≤ exp (d/6) := by
  have a : (5:ℝ)/2 ≤ exp 1 := by linarith [exp_one_gt_d9]
  have b : 39 ≤ exp 4 := by
    have h := pow_le_pow_left₀ (by norm_num) a 4
    rw [← exp_nat_mul] at h
    norm_num at h
    linarith
  have c : d ≤ exp (d/12) := by
    rw [show d/12 = 4 + (d/12-4) by ring,exp_add]
    nlinarith [mul_le_mul b (add_one_le_exp (d/12-4)) (by linarith) (exp_pos _).le]
  convert pow_le_pow_left₀ (by linarith) c 2 using 1
  rw [← exp_nat_mul]
  norm_num
  ring_nf

theorem loss_cost {d t r : ℝ} {u : ℕ} (hd : 65 ≤ d) (ht : 64*t < d*d)
    (hr : t+d ≤ r) (hu : (u : ℝ) ≤ r) (ht' : 0 ≤ t) :
    ((t+1) * exp (t+d/2-r)) * meanFactor (5/d) (exp 1)^u ≤ 1/32 := by
  have pos : 0 < d := by linarith
  have a : 0 ≤ 5/d := by positivity
  have b : 5/d ≤ 1 := by rw [div_le_iff₀ pos]; linarith
  have c : meanFactor (5/d) (exp 1) ≤ exp (10/d) := by
    unfold meanFactor
    have h := mul_le_mul_of_nonneg_left exp_one_lt_three.le a
    linarith [add_one_le_exp (10/d),show 10/d = 2*(5/d) by ring]
  have m : 0 ≤ meanFactor (5/d) (exp 1) :=
    add_nonneg (sub_nonneg.mpr b) (mul_nonneg a (exp_pos _).le)
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ m c u) (by positivity))
  rw [← exp_nat_mul,mul_assoc,← exp_add]
  have h : t+d/2-r + u*(10/d) ≤ -(d/6) := by
    rw [← mul_div_assoc,← le_sub_iff_add_le',div_le_iff₀ pos]
    nlinarith [mul_nonneg (show 0 ≤ r-(t+d) by linarith) (show 0 ≤ d-10 by linarith)]
  apply le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) (by positivity))
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  nlinarith [exp_large hd]

theorem miss_cost {d : ℝ} {u w : ℕ} (hd : 65 ≤ d) (hw : d ≤ (u : ℝ)+w) :
    (1-5/d)^u ≤ 1/8 + 2*(w : ℝ)/d := by
  have pos : 0 < d := by linarith
  have b : 5/d ≤ 1 := by rw [div_le_iff₀ pos]; linarith
  by_cases h : d ≤ 2*(w : ℝ)
  · have h' : 1 ≤ 2*(w : ℝ)/d := by rw [le_div_iff₀ pos]; linarith
    linarith [pow_le_one₀ (sub_nonneg.mpr b) (show 1-5/d ≤ 1 by
      have : 0 ≤ 5/d := by positivity
      linarith) (n := u)]
  have h' : 1-5/d ≤ exp (-(5/d)) := by linarith [add_one_le_exp (-(5/d))]
  apply le_trans (pow_le_pow_left₀ (sub_nonneg.mpr b) h' u)
  rw [← exp_nat_mul]
  have h'' : (u : ℝ) * -(5/d) ≤ -(5/2) := by
    rw [mul_neg,neg_le_neg_iff,← mul_div_assoc,le_div_iff₀ pos]
    linarith
  apply le_trans (exp_le_exp.mpr h'')
  have a : (5:ℝ)/2 ≤ exp 1 := by linarith [exp_one_gt_d9]
  have he : 8 ≤ exp (5/2) := by
    rw [show (5:ℝ)/2 = (1+1)+1/2 by norm_num,exp_add,exp_add]
    nlinarith [mul_le_mul (mul_le_mul a a (by norm_num) (exp_pos _).le)
      (add_one_le_exp (1/2)) (by norm_num) (by positivity)]
  rw [exp_neg]
  exact le_trans (by rw [← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num : (0:ℝ)<8)];linarith :
    (exp (5/2))⁻¹ ≤ 1/8) (le_add_of_nonneg_right (by positivity))

end Rainbow
